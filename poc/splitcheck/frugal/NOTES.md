# frugal-term: working notes (kept current so a restart loses nothing)

- 12-03 08:20. Baseline, frugal as merged, bigproof: own memory 119 / 323 / 785 MB at 1e3 / 1e4 / 3e4 leaves
  (23.5 KB a leaf). Parsing alone (tools/Drive --parse-only): 92 / 211 / 478 MB = 13.3 KB a leaf. So more than half
  of the memory is the parser, not the elaborator.
- 12-03 08:35. Phase 1 built: `termScope` in front of every built-in term elaborator (FRUGAL_TERM_BYTES). bigproof
  with scopes: 110 / 245 / 540 MB; i.e. parse + 2 KB a leaf. The scope does release the elaboration memory.
  Next: the parser (lazy parsing of large bracketed sub-terms), checks, robustness cases, item G (lints), item E.
- Always `. tests/env.sh` first: it pins the 4.34.0-rc2 binaries and LEAN_SYSROOT. A program that calls
  `findSysroot` (frugal, tools/Drive) from a directory without lean-toolchain otherwise makes elan fetch 4.36.0
  (happened once more on 12-03 08:06 through tools/Drive; uninstalled again with `elan toolchain uninstall`).
- 12-03 09:10. Phase 2 built: lazy parsing of large brackets (FRUGAL_LAZY_BYTES; `scanBrackets`,
  `lazyCategoryParserFn`, `parseLazy`, `elabLazy`, `openOps`). bigproof with scopes + lazy, both 2000 bytes:
  own memory 100 / 147 / 243 MB at 1e3 / 1e4 / 3e4 (off: 119 / 323 / 785): about 5 KB a leaf instead of 23.5.
  Checks pass at 1e4 (no axioms, statement identical, leanchecker accepts). Lazy alone (no scopes) does not help
  (666 MB at 3e4). Without writing the olean: 201 MB at 3e4, so ~40 MB of the peak is the module writer.
  Still to do: error-redo net in stepCommand, robustness cases, fanin, tables, item E, item G, merge the
  coordinator's snapshot-dropping change from frugal/Frugal.lean.
- 12-03 10:05. Merged the coordinator's snapshot-dropping change (EnvFields … FRUGAL_KEEP_SNAPSHOTS). Added: a
  command that reports an error with term features on is run again without them (messages are stock's);
  auxiliary theorems named `<decl>._term_<k>` with a counter of our own (Lean's generator would renumber
  `match_<n>`); recursion depth compensated; identifiers inside lazy brackets found for the script cut's pruning.
  tests/term_cases (11 files) × {scopes, lazy} with thresholds of 30 bytes: exit codes and messages equal to the
  reference, every reference constant identical in type (non-theorems in value), axioms unchanged, leanchecker
  accepts. Runner: tests/run_term_cases.sh. An accidental `env` in a shell loop printed the process environment
  into my tool output once (it contains an API key variable); nothing of it was written to any file.
- 12-03 11:20. Final state. Results in tests/results/: term_measure.txt, term_measure_100000.txt (bigproof 1e3 …
  1e5, fanin 1e3, 1e4: own memory per leaf 20.6 KB off, 13.8 KB scopes, 5.1 KB scopes + lazy), term_cases.txt and
  term_cases_fresh_process_each_command.txt (11 cases × 2 modes, 0 problems), cases_with_term_features.txt (the 17
  script-cut cases with term features on), async_on_off.txt (item G). README-term.md, DESIGN-streaming.md (item E).
  With both features off the module is byte-identical to frugal/'s on 10 files.
