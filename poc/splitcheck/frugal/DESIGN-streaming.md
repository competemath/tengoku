# Design note: a long tactic block that streams (item E)

Not built. Written after building the lazy parsing of large bracketed terms (`Frugal.lean`, "A large bracketed
term, parsed only when the elaborator reaches it"), which uses the same two entry points and shows they work.

## The problem

The script cut bounds what the elaborator holds, but the whole declaration is still parsed first: about 14 KB of
memory per step at the peak, about 4 KB per step kept as `Syntax` (and written into the first state link). At
1e6 steps that is 14 GB before the first tactic runs.

## The idea

Never build the `Syntax` of the block. The parser skips its text; the tactic runner parses one outermost step
at a time from the text, runs it, drops it.

### 1. Finding the block, at text level

One pass over the file, as `scanBrackets` does now (comments, strings, characters, `«…»` skipped): a `by` token
that ends a line, at bracket depth d, followed by a first token at column c on a later line. The block runs to
the first token that is not in a comment and either
* starts a line at a column smaller than c while the bracket depth is back to d, or
* is a closing bracket that takes the depth below d.

Only blocks of at least FRUGAL_STREAM_BYTES are recorded (start ↦ end, column). The rule is a guess of what
`sepByIndent` will accept; it is checked when the block is streamed (step 3) and a wrong guess is an error, not
a different proof.

Restrict it to the block that is the body of a declaration (`:= by` at the end of a line, depth 0). Blocks in
other positions can be passed to macros that take the sequence apart; the body of a declaration is only ever
handed to `Term.runTactic`.

### 2. Making the parser skip it

`Lean.Parser.categoryParserFnRef` (Lean/Parser/Basic.lean) holds "the parser of a syntax category"; the
environment reads it when it is made. `lazyCategoryParserFn` already replaces it for the category `term`. The
same wrapper, for the category `tactic`, at the recorded start of a block: push one node
`Frugal.lazySeq` whose atom carries (start, end) as its source positions, set the position to the end, skip
whitespace. `sepByIndent tactic "; "` (Lean/Parser/Term.lean, `tacticSeq1Indented`) then sees one item and no
further item, because the next token fails its column check exactly as it would after the real last step.
The command's syntax is then a few nodes.

### 3. Running it

`seqLoop` gets a sequence with the single step `Frugal.lazySeq`; a tactic elaborator for that kind does:

    pos := start
    while pos < end:
      parse one tactic at pos:  (categoryParserFnImpl `tactic).run ictx pmctx tokens state
          with ictx.endPos := end                       -- InputContext.endPos: nothing after the block is read
          and savedPos? := start in the parser context  -- what `withPosition` gives `checkColGt` inside a step
      the step must begin at column c (first step) or ≥ c (`checkColGe`), else stop with an error
      evalTactic step;   drop the syntax
      skip whitespace and comments; accept one `;` or a line break; pos := next token
    the last step must end at `end`

That is `Lean.Parser.ParserFn.run`, `Lean.Parser.categoryParserFnImpl`, `Lean.Parser.whitespace`,
`Lean.Elab.Tactic.evalTactic`; the term version of the first three is `parseLazy`.

### 4. The script cut on top of it

`runScript` now walks `steps : Array Syntax` and a `Piece` holds that array, a start index and `lastUse`
(identifier ↦ last step that names it). Streaming needs the same three things as text:

* a `Piece` holds (file offset of its first step, block end, block column) and the context it already holds.
  No `Syntax` is written to the state links; the first link shrinks from 4 KB a step to nothing.
* `lastUse` becomes identifier ↦ last byte offset where the word occurs in the block: one pass over the text
  (`noteIdents.words` does this already for lazily parsed brackets inside a script). The cut at offset p keeps
  the hypotheses whose name occurs at an offset ≥ p.
* the step budget counts steps as they are parsed.

The source text is in every process anyway (`Saved.source` already ties the state to it).

## What needs the block's syntax up front

Read in the 4.34 sources:

* The parser, to find where the command ends: replaced by the text rule of step 1.
* `Term.runTactic` (Lean/Elab/SyntheticMVars.lean): takes the `by` syntax, looks at `tacticCode[1]` only to
  hand it to `evalTactic`, and at the snapshot for incremental reuse (`tacSnap?`), which is `none` in this
  front end.
* Info trees and linters (unused tactic, unreachable tactic, unused variables): they walk the command's
  syntax. This front end has info trees off; a linter that walks syntax would not see inside the block.
* Error recovery: stock parses the whole block first, so a parse error in step k is reported before step 1
  runs, and the steps before the error are then elaborated with the rest missing. Streaming finds the parse
  error after running k-1 steps. The command must then be run again without streaming (the net that
  `stepCommand` already has for term features), so the messages are stock's.

## What would break, or needs care

* The column rule. `checkColGe` compares code-point columns; tabs, a first step on the same line as `by`
  (`by simp` then more lines), `<;>` or `|` continuation lines at the block's column, and `by` blocks ended by a
  dedent inside brackets all need the text rule to agree with the parser. Every disagreement shows up as "the
  last step does not end at `end`" or as a parse error, then the command is run again without streaming:
  slower, not wrong.
* `termination_by` / `decreasing_by` / `where` after the block: they sit at a smaller column, so the rule
  ends the block before them; to be tested.
* Steps that are themselves enormous (a bullet with 100,000 lines) are still parsed whole. The same wrapper can
  make the body of `·`, `case … =>`, `next =>` lazy, but those are reached through macros and elaborators that
  may look at the sequence; only the declaration's own block is safe without reading each of them.
* A macro that produces the declaration (the `by` block is then in a quotation or built by code): not streamed;
  the text rule only sees source text and `quotDepth` > 0 turns the wrapper off.
* Tokens. A step is parsed with the token table and the open namespaces of the moment it runs. Inside one
  proof nothing can add syntax, and `open … in` / `set_option … in` steps scope over their own step, so this
  is the same table stock used; it would differ only if a tactic changed the environment's parser state, which
  core tactics do not.
* Messages that print the remaining goals with positions are unchanged (positions are real file positions).

## What I think

Feasible, about the size of the lazy-term change (the text scan, twenty lines in the parser wrapper, a
streaming loop, `Piece` as offsets). The risk is concentrated in the block-boundary rule, and it fails safe.
It removes the 14 KB a step of parsing and the 4 KB a step in the first state link, which are now the largest
costs of a long script; what remains per step is the proof term (about 0.4 KB) and the text itself.
