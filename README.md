<p align="center"><img src="logo.png" alt="Tengoku" width="200"></p>
<h1 align="center">Tengoku (天国)</h1>
<p align="center"><em>Formal mathematics from hundreds of public Lean projects, on one Lean version, machine-checked.</em></p>
<p align="center"><sub>天国 can be read as "sky kingdom" or "heavenly abode": the hope is that the useful knowledge in this repository reaches the skies.</sub></p>
<p align="center">
<a href="lean-toolchain"><img src="https://img.shields.io/badge/dynamic/regex?url=https%3A%2F%2Fraw.githubusercontent.com%2Fcompetemath%2Ftengoku%2Fmain%2Flean-toolchain&search=v%5B0-9.%5D%2B%28-rc%5B0-9%5D%2B%29%3F&label=Lean%204&color=blue" alt="Lean 4 toolchain"></a>
<a href="https://competemath.com/tengoku"><img src="https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fcompetemath.com%2Fapi%2Ftengoku%2Fstats&query=%24.trusted&label=trusted%20theorems&color=2e7d32" alt="Trusted theorems"></a>
<a href="https://competemath.com/tengoku"><img src="https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fcompetemath.com%2Fapi%2Ftengoku%2Fstats&query=%24.trustedLibraries&label=sources%20in%20trusted&color=2e7d32" alt="Sources in trusted"></a>
</p>
<p align="center">
<a href="LICENSE"><img src="https://img.shields.io/badge/licence-Apache--2.0-blue" alt="Licence: Apache-2.0"></a>
<a href="https://doi.org/10.5281/zenodo.23050400"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.23050400.svg" alt="DOI"></a>
<a href="https://scorecard.dev/viewer/?uri=github.com/competemath/tengoku"><img src="https://api.scorecard.dev/projects/github.com/competemath/tengoku/badge" alt="OpenSSF Scorecard"></a>
<a href="https://www.bestpractices.dev/projects/15102"><img src="https://www.bestpractices.dev/projects/15102/badge" alt="OpenSSF Best Practices"></a>
<a href="https://app.fossa.com/projects/git%2Bgithub.com%2Fcompetemath%2Ftengoku?ref=badge_small"><img src="https://app.fossa.com/api/projects/git%2Bgithub.com%2Fcompetemath%2Ftengoku.svg?type=small" alt="FOSSA Status"></a>
<a href="https://sonarcloud.io/summary/new_code?id=competemath_tengoku"><img src="https://sonarcloud.io/api/project_badges/measure?project=competemath_tengoku&amp;metric=alert_status" alt="SonarQube Cloud quality gate"></a>
<a href="https://codecov.io/gh/competemath/tengoku"><img src="https://codecov.io/gh/competemath/tengoku/graph/badge.svg" alt="Codecov"></a>
</p>
<p align="center"><a href="#search">Search</a> · <a href="#connect-an-ai-agent">Connect an AI agent</a> · <a href="#use-it-in-lean">Use it in Lean</a> · <a href="#bulk-data-and-ai-training">Training data</a> · <a href="#contributing">Contributing</a></p>

> [!NOTE]
> **Pin a numbered release for stable environments.** [`v2.0.0`](https://github.com/competemath/tengoku/releases/tag/v2.0.0) (dataset, [DOI `10.5281/zenodo.25632297`](https://doi.org/10.5281/zenodo.25632297)) and [`source-v2.0.0`](https://github.com/competemath/tengoku/releases/tag/source-v2.0.0) (buildable source + permanently retained cache) are live; see [What a release promises](docs/stability.md) and [Dataset v2 and migration](docs/v2.md). `main` moves continuously between releases.
>
> **Heavy intakes are currently paused** while `v2.0.0` settles ahead of the next toolchain wave.

**The problem:** formal mathematics in Lean 4 is spread across hundreds of public projects, each tied to its own
version of Lean and its libraries. They can't be used together or searched together, and each has to be checked by
hand before you can rely on it.

**Tengoku** brings them onto one Lean version, builds them as a single library, and checks every theorem before
marking it _trusted_.

- **One library.** Theorems from hundreds of projects load and work _together_: Mathlib, the Equational Theories
  Project, Carleson's theorem, the Polynomial Freiman–Ruzsa conjecture, the Imperial College Fermat's Last Theorem
  project, and many more.
- **Enforced regulation.** A theorem is trusted only if it builds from scratch with no gaps (`sorry`),
  relies on nothing but Lean's three standard axioms, has assumptions that can all hold at once, and cannot run code
  on your machine. Every translation is proved to imply the original, and a second, independent proof checker
  re-checks the whole library every day.
- **Traceable.** Every theorem links to the exact version of the file it came from, with its licence and credit.
  Nothing is deleted: a mistake is withdrawn with a note saying where to look instead.
- **Built for understanding.** Search in plain English or by name, on the
  [web](https://competemath.com/tengoku) or over a free [HTTP API](docs/api.md). Any agent that speaks MCP can also
  search the library, step through proofs and check its work through [Leak](https://competemath.com/about/leak).
- **Verifiable.** Compiled builds are signed so you can check where they came from, and dataset releases have a DOI.

_Trusted_ means every automated check passed, not that a mathematician has read the statement. Make sure a theorem
says what you need before you use it.

**Answers now arrive before understanding does.** Tengoku also aims to help understanding catch up: every theorem is
open Lean you can read, search in plain English, follow one move at a time, and trace back to the people who wrote
it. As [Terence Tao put it](https://www.sciencefriday.com/segments/terence-tao-ai-math-solutions/), mathematics
"fundamentally is about understanding."

## Quick start

### Search

At [competemath.com/tengoku](https://competemath.com/tengoku), or from a terminal:

```bash
curl -G https://competemath.com/api/tengoku/search \
  --data-urlencode "q=Fermat's last theorem for n = 3"
```

```json
{"results": [
  {
    "name": "fermatLastTheoremThree",
    "statement": "FermatLastTheoremFor 3",
    "status": "trusted",
    "library": "number-theory",
    "sourceUrl": "https://github.com/competemath/tengoku/blob/8cfa337c09cfc7ade3b3f024cfa82a436f700349/Tengoku/NumberTheory/FLT/Three.lean#L749"
  },
  …
]}
```

You get up to 30 hits, best first. `sourceUrl` points at the exact line, at a fixed version of the file. The
[API reference](docs/api.md) lists every field.

### Connect an AI agent

[Leak](https://competemath.com/about/leak) gives an agent tools for working in Tengoku; it is not a prover itself.
It is free with no sign-up, and comes with no uptime guarantee. In Claude Code:

```bash
claude mcp add --transport sse tengoku-search https://barkingtree-leak-i.hf.space/sse
claude mcp add --transport sse tengoku-proof  https://barkingtree-leak-ii.hf.space/sse
claude mcp add --transport sse tengoku-verify https://barkingtree-leak-iv.hf.space/sse
```

Any other MCP client can use the same URLs. To test the connection, ask your agent: _"Find the statement of Fermat's
last theorem for n = 3 in Tengoku."_

| Tool | What it does | Code |
| --- | --- | --- |
| `tengoku-search` | Finds theorems by name, by the shape of the statement, or by meaning | [Leak I](https://github.com/mikael-bashir/leak-i) |
| `tengoku-proof` | Steps through a proof one move at a time | [Leak II](https://github.com/mikael-bashir/leak-ii) |
| `tengoku-verify` | Checks a finished proof with Lean | [Leak IV](https://github.com/mikael-bashir/leak-iv) |

To host your own, see the [service code](https://github.com/mikael-bashir/leak-services).

### Use it in Lean

You need `git`, `zstd`, `tar`, `curl`, `python3`, [elan](https://github.com/leanprover/elan) and about 60 GB of
free disk.

> [!NOTE]
> Measured in December 2026 on a 2021 M1 Pro (8 cores, 16 GB). The compiled download is 13.3 GB: about 15 minutes
> at 120 Mbit/s, then under 3 minutes to unpack to 44 GB. Compiling it yourself takes about 5 days. The library is
> 48,750 Lean files (548 MB), and the clone is about 6 GB.

```bash
git clone https://github.com/competemath/tengoku.git && cd tengoku
scripts/cache.sh get   # downloads the compiled library from the latest release
```

Then `import Tengoku.All` for everything, or `import Tengoku.<Project>` for one project. Mathlib is already inside
Tengoku, so use Tengoku in place of Mathlib, not alongside it. To check your setup, save this as `Check.lean` in the
clone and run `lake env lean Check.lean`. It names a result from the Equational Theories Project, not from Mathlib:

```lean
import Tengoku.EquationalTheories

#check EquationalTheories.Equation255_implies_Equation1
```

### Bulk data, Lean pins, and proving cores

- **Dataset & papers:** pin a numbered dataset release ([`v2.0.0`](https://github.com/competemath/tengoku/releases/tag/v2.0.0), [DOI `10.5281/zenodo.25632297`](https://doi.org/10.5281/zenodo.25632297)) and read [Training on Tengoku](docs/for-labs.md).
- **Building Lean code on Tengoku:** pin the matching source release ([`source-v2.0.0`](https://github.com/competemath/tengoku/releases/tag/source-v2.0.0)), whose compiled cache is retained permanently ([releases](docs/releases.md), [what a release promises](docs/stability.md)).
- **Interactive agents vs curated proving core:** use [Leak](https://competemath.com/about/leak) to search and verify over MCP against the full aggregate; use [Tengai](https://github.com/competemath/tengai) / [Tenro](https://github.com/competemath/tenro) when you want a small, canonical, fast-loading proving core extracted from Tengoku.

## Contributing

**Tengoku no longer accepts theorems from authors by pull request.** It only harvests theorems from public projects
formally registered in its ingestion pipeline.

You can still help:

- Found a wrong statement, a credit that should change, or anything else? [Open an issue](https://github.com/competemath/tengoku/issues/new).
- Use [the site](https://competemath.com) and [Leak](https://github.com/mikael-bashir/leak-services), tell us what
  is wrong with them, or improve them.
- This repository changes faster than a person can follow, so working on it realistically needs AI help. If you
  want to help but can't use AI tools, or have an unusual idea, [get in touch](mailto:bashir.mikael@outlook.com?subject=Tengoku).

[Code of Conduct](https://github.com/competemath/.github/blob/main/CODE_OF_CONDUCT.md) · [Posting guidelines](https://github.com/competemath/.github/blob/main/POSTING.md) · [Report a security problem](SECURITY.md) (unsure? assume it is one)

## Learn more

**What Tengoku checks, and why**

- [What Tengoku checks](docs/why-tengoku.md), and [how it stays reliable](docs/reliability.md)
- [Why Tengoku doesn't trust its own tools](docs/why-cynical.md): real cases of Lean 4 going wrong
- [Where Tengoku is heading](GOALS.md)
- [The full manual](https://competemath.com/about/tengoku)

**Using it, releases and compliance**

- [Releases](docs/releases.md), [what a release promises](docs/stability.md), and [dataset v2 & migration](docs/v2.md)
- [Security and licence compliance](docs/openchain/README.md): written against OpenChain ISO/IEC 18974 and 5230,
  not yet conformant
- [Acknowledgements](docs/acknowledgements.md): the projects and people Tengoku stands on

**Cite it:** [10.5281/zenodo.23050400](https://doi.org/10.5281/zenodo.23050400), or the _Cite this repository_ button.

<details>
<summary>BibTeX</summary>

```bibtex
@misc{tengoku,
  title  = {Tengoku: one verified Lean 4 tree of formal mathematics, with provenance},
  author = {{Tengoku contributors} and Bashir, Mikael},
  doi    = {10.5281/zenodo.23050400},
  url    = {https://github.com/competemath/tengoku},
  note   = {Dataset. Please cite the release you used.}
}
```

</details>

## Thanks

Tengoku is built on the Lean and Mathlib ecosystem. To the authors who make it possible: thank you.

<a href="https://snyk.io"><img src="https://cdn.simpleicons.org/snyk" height="18" alt="Snyk"></a>&nbsp;**Security, with [Snyk](https://snyk.io).** Tengoku is proud to be a member of Snyk's [Secure Developer Program](https://snyk.io/open-source/), which arms open-source maintainers with its advanced developer-security platform.

<a href="https://gitar.ai"><img src="docs/img/gitar.svg" height="18" alt="Gitar"></a>&nbsp;**Code review and CI repair, with [Gitar](https://gitar.ai).** Tengoku is proud to have been admitted to Gitar's open-source program, which gives open-source maintainers its AI code-review and CI-fixing agent.

## Funding and affiliation

Tengoku is one of the services of [CompeteMath](https://competemath.com/about). CompeteMath has no intention of generating income with any of its projects. CompeteMath is not affiliated with, nor does it support, any particular organization, corporate entity, or political group. Anyone considering donating or partnering with us should know that Tengoku will not allow any influence over the governance of this repository, nor its accessibility, the integrity of its contents, or [Tengoku's goals](GOALS.md).
