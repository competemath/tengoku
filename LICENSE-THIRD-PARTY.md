# Third-party licences

Tengoku is licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)), **except** for the
third-party material listed below, which stays under its upstream licence. Nothing here relicenses anyone's work.

## 1. Seeded packages (`Tengoku/`)

The tree was seeded by folding the source files of these packages into topic paths (`scripts/seed.py`).
Seeded files are copied as they are upstream, copyright headers included wherever the upstream file has one;
the aggregator modules (`Tengoku/Seed/Std.lean` and the like) are generated.

| Package | Upstream | Licence | Folded into |
|---|---|---|---|
| Mathlib | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | `Tengoku/` (topic paths) |
| Batteries | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | Apache-2.0 | `Tengoku/Seed/Std/` |
| Aesop | [leanprover-community/aesop](https://github.com/leanprover-community/aesop) | Apache-2.0 | `Tengoku/Seed/Tactic/Aesop/` |
| Qq | [leanprover-community/quote4](https://github.com/leanprover-community/quote4) | Apache-2.0 | `Tengoku/Seed/Meta/Qq/` |
| ProofWidgets | [leanprover-community/ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4) | Apache-2.0 | `Tengoku/Seed/Widgets/`, `widget/` |
| Plausible | [leanprover-community/plausible](https://github.com/leanprover-community/plausible) | Apache-2.0 | `Tengoku/Seed/Testing/Random/` |
| LeanSearchClient | [leanprover-community/LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | Apache-2.0 | `Tengoku/Seed/Search/LeanSearchClient/` |
| import-graph | [leanprover-community/import-graph](https://github.com/leanprover-community/import-graph) | Apache-2.0 | `Tengoku/Seed/Meta/ImportGraph/` |
| lean4-cli | [leanprover/lean4-cli](https://github.com/leanprover/lean4-cli) | MIT | `Tengoku/Seed/Meta/Cli/` |

lean4-cli is MIT-licensed: `Copyright (c) 2021 mhuisi` ([licence](https://github.com/leanprover/lean4-cli/blob/main/LICENSE)). The MIT permission notice is reproduced in section 4.

## 2. Records from registered libraries (`data/`) and the modules generated from them

Each record in `data/tentative/`, `data/staging/` and `data/trusted/` names its origin in `source_url`, and each
library's licence is recorded in `schemas/sources.json` (`licences`). A record, and any module under
`Tengoku/<Library>/` generated from it, is distributed under the licence of the library it came from.

The records in `data/trusted/mathlib-*.jsonl` describe the seeded Mathlib and are Apache-2.0 like it.

The records from [competemath.com](https://competemath.com/practice/problems) are Apache-2.0: their author
released them under it, and the site's terms release problems and proofs under it when posted.

94 registered libraries are Apache-2.0, the same licence as this repository; their copyright
notices are those of the upstream repositories linked in `schemas/sources.json`. That count is from 2026-09-25;
every registered library not in the table below is Apache-2.0, and the NOTICE file of each one that ships one is
reproduced in [NOTICE](NOTICE).

The libraries under other licences:

| Licence | Library | Registry keys | Upstream copyright | Files |
|---|---|---|---|---|
| BSD-3-Clause | [keilambda/ttfpi](https://github.com/keilambda/ttfpi) | `ttfpi` | Copyright (c) 2024, thelissimus | `data/tentative/ttfpi.jsonl` |
| BSD-3-Clause | [Verified-zkEVM/zkLean](https://github.com/Verified-zkEVM/zkLean) | `zklean` | Copyright (c) 2026, Galois, Inc. | `data/tentative/zklean.jsonl` |
| MIT | [32805433/Adian-Rabin](https://github.com/32805433/Adian-Rabin) | `adian-rabin` | Copyright (c) 2026 Qiuyu Ren | `data/tentative/adian-rabin.jsonl`, `Tengoku/AdianRabin/` |
| MIT | [a2435191/lean-logic-formalization](https://github.com/a2435191/lean-logic-formalization) | `lean-logic-formalization` | Copyright (c) 2025 William Bradley | `data/tentative/lean-logic-formalization.jsonl` |
| MIT | [afletcher22/Rank3KUM](https://github.com/afletcher22/Rank3KUM) | `rank3kum` | Copyright (c) 2026 Austen Fletcher | `data/tentative/rank3kum.jsonl`, `Tengoku/Rank3kum/` |
| MIT | [AxiomMath/Biswal](https://github.com/AxiomMath/Biswal) | `biswal` | Copyright (c) 2026 Axiom Math. | `data/tentative/biswal.jsonl` |
| MIT | [AxiomMath/partial-regularity](https://github.com/AxiomMath/partial-regularity) | `partial-regularity` | Copyright (c) 2026 Axiom Math. | `data/tentative/partial-regularity.jsonl`, `Tengoku/PartialRegularity/` |
| MIT | [AxiomMath/PartitionPolynomial](https://github.com/AxiomMath/PartitionPolynomial) | `partitionpolynomial` | Copyright (c) 2026 Axiom Math. | `data/tentative/partitionpolynomial.jsonl` |
| MIT | [AxiomMath/ramanujan-tau-misses-primes](https://github.com/AxiomMath/ramanujan-tau-misses-primes) | `ramanujan-tau-misses-primes` | Copyright (c) 2026 Axiom Math. | `data/tentative/ramanujan-tau-misses-primes.jsonl`, `Tengoku/RamanujanTauMissesPrimes/` |
| MIT | [AxiomMath/record-compositions](https://github.com/AxiomMath/record-compositions) | `record-compositions` | Copyright (c) 2026 Axiom Math. | `data/tentative/record-compositions.jsonl` |
| MIT | [b-mehta/PrimeCert](https://github.com/b-mehta/PrimeCert) | none | Copyright (c) 2026 Bhavik Mehta | none yet |
| MIT; some files Apache-2.0 | [chris-dare-dev/derived-alg-geo-lean](https://github.com/chris-dare-dev/derived-alg-geo-lean) | `derived-alg-geo-lean` | Copyright (c) 2026 Chris Dare; copyright notice that is included in or attached to the work; copyright license to reproduce, prepare Derivative Works of,; Copyright {yyyy} {name of copyright owner} | `data/tentative/derived-alg-geo-lean.jsonl`, `Tengoku/DerivedAlgGeoLean/` |
| MIT | [Diudiutse/Lean-Formalization-of-an-Inequality-for-Strongly-Regular-Graphs](https://github.com/Diudiutse/Lean-Formalization-of-an-Inequality-for-Strongly-Regular-Graphs) | `lean-formalization-of-an-inequality-for-strongly-regular-graphs` | Copyright (c) 2026 SRGInequality contributors | `data/tentative/lean-formalization-of-an-inequality-for-strongly-regular-graphs.jsonl`, `Tengoku/LeanFormalizationOfAnInequalityForStronglyRegularGraphs/` |
| MIT | [DongzheZheng/Kurosh-Problem-at-GK-Dimension-Two](https://github.com/DongzheZheng/Kurosh-Problem-at-GK-Dimension-Two) | `kurosh-problem-at-gk-dimension-two` | Copyright (c) 2026 Denzel Zheng | `data/tentative/kurosh-problem-at-gk-dimension-two.jsonl`, `Tengoku/KuroshProblemAtGkDimensionTwo/` |
| MIT | [Ghostintheshell-iuseArchbtw/The-Iwasawa-Tower-Law-for-Ramanujan-s-Third-Order-Mock-Theta-Function](https://github.com/Ghostintheshell-iuseArchbtw/The-Iwasawa-Tower-Law-for-Ramanujan-s-Third-Order-Mock-Theta-Function) | `the-iwasawa-tower-law-for-ramanujan-s-third-order-mock-theta-function` | Copyright (c) 2026 Joesph D. Burke III | `data/tentative/the-iwasawa-tower-law-for-ramanujan-s-third-order-mock-theta-function.jsonl`, `Tengoku/TheIwasawaTowerLawForRamanujanSThirdOrderMockThetaFunction/` |
| MIT | [Hanziwww/erdos260](https://github.com/Hanziwww/erdos260) | `erdos260` | Copyright (c) 2026 Han Wang | `data/tentative/erdos260.jsonl`, `Tengoku/Erdos260/` |
| MIT | [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) | `fixed-point-theorems-lean4` | Copyright (c) 2026 harfe | `Tengoku/FixedPointTheoremsLean4/` |
| MIT | [Janzert/nice-numbers-lean](https://github.com/Janzert/nice-numbers-lean) | `nice-numbers-lean` | Copyright (c) 2026 Brian Haskin | `data/tentative/nice-numbers-lean.jsonl`, `Tengoku/NiceNumbersLean/` |
| MIT | [jaumededios/LMLF](https://github.com/jaumededios/LMLF) | `lmlf` | Copyright (c) 2026 LMLF contributors | `data/tentative/lmlf.jsonl`, `Tengoku/Lmlf/` |
| MIT | [JD-Jones-ASES/gnm-lean](https://github.com/JD-Jones-ASES/gnm-lean) | `gnm-lean` | Copyright (c) 2026 JD Jones | `data/tentative/gnm-lean.jsonl`, `Tengoku/GnmLean/` |
| MIT | [jiji7879/magic-squares-fields-lean](https://github.com/jiji7879/magic-squares-fields-lean) | `magic-squares-fields-lean` | Copyright (c) 2026 David Lai | `data/tentative/magic-squares-fields-lean.jsonl`, `Tengoku/MagicSquaresFieldsLean/` |
| MIT | [jimpeebles/rainich-kaluza-reconstruction](https://github.com/jimpeebles/rainich-kaluza-reconstruction) | `rainich-kaluza-reconstruction` | Copyright (c) 2026 James Kehoe | `Tengoku/RainichKaluzaReconstruction/` |
| MIT | [K-Yamada-2002/hall-ray](https://github.com/K-Yamada-2002/hall-ray) | `hall-ray` | Copyright (c) 2026 K-Yamada-2002 | `data/tentative/hall-ray.jsonl`, `Tengoku/HallRay/` |
| MIT | [Katsuya-Tagawa-research/closure-residue-p3-lean](https://github.com/Katsuya-Tagawa-research/closure-residue-p3-lean) | `closure-residue-p3-lean` | Copyright (c) 2026 Katsuya Tagawa | `data/tentative/closure-residue-p3-lean.jsonl`, `Tengoku/ClosureResidueP3Lean/` |
| MIT | [LingYi-Liang/squarefree-fuglede-lean](https://github.com/LingYi-Liang/squarefree-fuglede-lean) | `squarefree-fuglede-lean` | Copyright (c) 2026 Jiahui Liang | `data/tentative/squarefree-fuglede-lean.jsonl`, `Tengoku/SquarefreeFugledeLean/` |
| MIT | [ljhfafa/jsp-000290-lean](https://github.com/ljhfafa/jsp-000290-lean) | `jsp-000290-lean` | Copyright (c) 2026 ljhfafa | `data/tentative/jsp-000290-lean.jsonl`, `Tengoku/Jsp000290Lean/` |
| MIT | [loganrjmurphy/LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid) | `leaneuclid` | Copyright (c) 2024 Logan Murphy | `data/tentative/leaneuclid.jsonl` |
| MIT | [long-mathematics/duistermaat-van-der-kallen-nonvanishing](https://github.com/long-mathematics/duistermaat-van-der-kallen-nonvanishing) | `duistermaat-van-der-kallen-nonvanishing` | Copyright (c) 2026 long-mathematics | `data/tentative/duistermaat-van-der-kallen-nonvanishing.jsonl`, `Tengoku/DuistermaatVanDerKallenNonvanishing/` |
| MIT | [long-mathematics/entropy-constrained-missing-mass](https://github.com/long-mathematics/entropy-constrained-missing-mass) | `entropy-constrained-missing-mass` | Copyright (c) 2026 long-mathematics | `data/tentative/entropy-constrained-missing-mass.jsonl`, `Tengoku/EntropyConstrainedMissingMass/` |
| MIT | [long-mathematics/rank-two-poisson-counterexample](https://github.com/long-mathematics/rank-two-poisson-counterexample) | `rank-two-poisson-counterexample` | Copyright (c) 2026 long-mathematics | `data/tentative/rank-two-poisson-counterexample.jsonl`, `Tengoku/RankTwoPoissonCounterexample/` |
| MIT | [long-mathematics/xz-mathieu-su2-counterexamples](https://github.com/long-mathematics/xz-mathieu-su2-counterexamples) | `xz-mathieu-su2-counterexamples` | Copyright (c) 2026 long-mathematics | `data/tentative/xz-mathieu-su2-counterexamples.jsonl`, `Tengoku/XzMathieuSu2Counterexamples/` |
| MIT | [marcotom/Negative-Power-Means](https://github.com/marcotom/Negative-Power-Means) | `negative-power-means` | Copyright (c) 2026 Marco Tomamichel | `data/tentative/negative-power-means.jsonl`, `Tengoku/NegativePowerMeans/` |
| MIT | [mekty2012/OddCycleGoodman-lean](https://github.com/mekty2012/OddCycleGoodman-lean) | `oddcyclegoodman-lean` | Copyright (c) 2026 TaeYoung Kim | `data/tentative/oddcyclegoodman-lean.jsonl`, `Tengoku/OddcyclegoodmanLean/` |
| MIT | [miosync-masa/ck-hopf-formalization](https://github.com/miosync-masa/ck-hopf-formalization) | `ck-hopf-formalization` | Copyright (c) 2026 MASAMICHI IIZUMI | `data/tentative/ck-hopf-formalization.jsonl`, `Tengoku/CkHopfFormalization/` |
| MIT | [peilinliu66-dev/jsp-000198-lean](https://github.com/peilinliu66-dev/jsp-000198-lean) | `jsp-000198-lean` | Copyright (c) 2026 JSP-000198 formalization contributors | `data/tentative/jsp-000198-lean.jsonl`, `Tengoku/Jsp000198Lean/` |
| MIT | [pmaronow/at-palomar](https://github.com/pmaronow/at-palomar) | `at-palomar` | Copyright (c) 2026 P. M. Aronow and Patrick Lopatto | `data/tentative/at-palomar.jsonl`, `Tengoku/AtPalomar/` |
| MIT | [project-numina/LeanGeo](https://github.com/project-numina/LeanGeo) | `leangeo` | Copyright (c) 2024 Logan Murphy | `data/tentative/leangeo.jsonl` |
| MIT | [RamenSensei/HellingerRepoLean4](https://github.com/RamenSensei/HellingerRepoLean4) | `hellingerrepolean4` | Copyright (c) 2026 HONGREN CHEN | `data/tentative/hellingerrepolean4.jsonl`, `Tengoku/Hellingerrepolean4/` |
| MIT | [randyxian08/jsp000937-lean](https://github.com/randyxian08/jsp000937-lean) | `jsp000937-lean` | Copyright (c) 2026 Ethan Yang; Copyright (c) 2026 randyxian08 (free-node and logarithmic extensions) | `data/tentative/jsp000937-lean.jsonl`, `Tengoku/Jsp000937Lean/` |
| MIT | [randyxian08/jsp000958-lean](https://github.com/randyxian08/jsp000958-lean) | `jsp000958-lean` | Copyright (c) 2026 randyxian08 | `data/tentative/jsp000958-lean.jsonl`, `Tengoku/Jsp000958Lean/` |
| MIT | [ritsumei-aoi/osp-triviality](https://github.com/ritsumei-aoi/osp-triviality) | `osp-triviality` | Copyright (c) 2026 ritsumei-aoi | `data/tentative/osp-triviality.jsonl`, `Tengoku/OspTriviality/` |
| MIT | [Robby955/FormalSLT](https://github.com/Robby955/FormalSLT) | `formalslt` | Copyright (c) 2026 Robby Sneiderman | `data/tentative/formalslt.jsonl` |
| MIT | [rvazdev-ex/quartet_distance_bandelt_dress](https://github.com/rvazdev-ex/quartet_distance_bandelt_dress) | `quartet-distance-bandelt-dress` | Copyright (c) 2026 Ricardo Valencia Albornoz | `data/tentative/quartet-distance-bandelt-dress.jsonl`, `Tengoku/QuartetDistanceBandeltDress/` |
| MIT | [schildep/verified-3d-mesh-intersection](https://github.com/schildep/verified-3d-mesh-intersection) | `verified-3d-mesh-intersection` | Copyright (c) 2026 P Schilde | `data/tentative/verified-3d-mesh-intersection.jsonl` |
| MIT | [schildep/verified-polygon-intersection](https://github.com/schildep/verified-polygon-intersection) | `verified-polygon-intersection` | Copyright (c) 2026 P Schilde | `data/tentative/verified-polygon-intersection.jsonl` |
| MIT | [sichen-wang/tuza-lean](https://github.com/sichen-wang/tuza-lean) | `tuza-lean` | Copyright (c) 2026 Sichen Wang | `data/tentative/tuza-lean.jsonl`, `Tengoku/TuzaLean/` |
| MIT | [siqiliu-tsinghua/tautology](https://github.com/siqiliu-tsinghua/tautology) | `tautology` | Copyright (c) 2026 Si-Qi Liu | `data/tentative/tautology.jsonl` |
| MIT | [stalex444/pdt-lean](https://github.com/stalex444/pdt-lean) | `pdt-lean` | Copyright (c) 2026 Stephanie Alexander | `data/tentative/pdt-lean.jsonl`, `Tengoku/PdtLean/` |
| MIT | [stalex444/salem-theorem](https://github.com/stalex444/salem-theorem) | `salem-theorem` | Copyright (c) 2026 Stephanie Alexander | `data/tentative/salem-theorem.jsonl`, `Tengoku/SalemTheorem/` |
| MIT | [tigerisaac/zanello-lc](https://github.com/tigerisaac/zanello-lc) | `zanello-lc` | Copyright (c) 2026 Isaac Zhang | `data/tentative/zanello-lc.jsonl`, `Tengoku/ZanelloLc/` |
| MIT | [TJC-LP/goemans](https://github.com/TJC-LP/goemans) | `goemans` | Copyright (c) 2026 TJC L.P. | `data/intake/goemans/`, `Tengoku/Goemans/` |
| MIT | [Verified-zkEVM/clean](https://github.com/Verified-zkEVM/clean) | `zkevm-clean` | Copyright (c) 2024-2025 zkSecurity, LLC | `data/tentative/zkevm-clean.jsonl` |
| MIT | [Verified-zkEVM/evm-asm](https://github.com/Verified-zkEVM/evm-asm) | `evm-asm` | Copyright (c) 2026 ZkSecurity | `data/tentative/evm-asm.jsonl` |
| MIT | [vltanh/lean4-analysis-tao](https://github.com/vltanh/lean4-analysis-tao) | `lean4-analysis-tao` | Copyright (c) 2025 The-Anh Vu-Le | `data/tentative/lean4-analysis-tao.jsonl` |
| MIT | [Wang060919/jsp-000936-unit-circle-lean](https://github.com/Wang060919/jsp-000936-unit-circle-lean) | `jsp-000936-unit-circle-lean` | Copyright (c) 2026 wang060919 | `data/tentative/jsp-000936-unit-circle-lean.jsonl`, `Tengoku/Jsp000936UnitCircleLean/` |
| MIT | [wzskytop/tusnady-lean](https://github.com/wzskytop/tusnady-lean) | `tusnady-lean` | Copyright (c) 2026 Zhewei Wei | `data/tentative/tusnady-lean.jsonl`, `Tengoku/TusnadyLean/` |
| MIT | [yoshiyoyoyo44/erdos278](https://github.com/yoshiyoyoyo44/erdos278) | `erdos278` | Copyright (c) 2026 Yoshiharu Onishi | `data/tentative/erdos278.jsonl`, `Tengoku/Erdos278/` |
| MIT | [zakharov2k/EGZ-formal-proof](https://github.com/zakharov2k/EGZ-formal-proof) | `egz-formal-proof` | Copyright (c) 2026 Dmitrii Zakharov | `data/tentative/egz-formal-proof.jsonl`, `Tengoku/EgzFormalProof/` |
| MIT | [Zelaron/bezout-counterexample-lean](https://github.com/Zelaron/bezout-counterexample-lean) | `bezout-counterexample-lean` | Copyright (c) 2026 Christian Hägg and Anders Mörtberg | `data/tentative/bezout-counterexample-lean.jsonl`, `Tengoku/BezoutCounterexampleLean/` |

Only permissively licensed libraries are registered. Copyleft material (GPL, AGPL, LGPL and the like)
cannot be compiled into one Apache-2.0 tree with everything else, so a source under such a licence is
not accepted.

| MIT | [rndmx/Integ-rare](https://github.com/rndmx/Integ-rare) | `integ-rare` | Copyright (c) 2026 Arnaud Mayeux | registered (pending intake) |

## 3. Changes made to upstream material

As Apache-2.0 section 4(b) asks, the changes this repository makes to what it redistributes:

- **Seeded packages** (`scripts/seed.py`): files are moved to topic paths under `Tengoku/`; `import`
  lines, including module-system forms such as `public import`, are rewritten to the new module names;
  instance names Lean derives from the module root change their suffix from `_mathlib` to `_tengoku`;
  the root module `Tengoku.lean` gains a header comment and imports of the other seeded roots;
  ProofWidgets' demo modules are left out; `lakefile.toml` sets `maxSynthPendingDepth = 3`, as Mathlib's
  own lakefile does. Every seeded file that was changed says so in a line at its top, naming the package
  and commit it came from (`scripts/notices.py`); nothing else in a seeded file is edited.
- **Records** (`data/`): a statement and its proof are copied from the source file, with the context
  above it. Translated records are re-elaborated on this tree's toolchain, and an agent may rewrite
  the proof, or restate definitions without the source's notations, so that it compiles there.
- **Generated modules** (`Tengoku/<Library>/`, `scripts/generate.py`): records are wrapped in the
  library's namespace, their imports mapped onto the tree, corpus-only attributes stripped, and
  definitions shared by several records emitted once.

## 4. Removed sources

Earlier commits of this repository contained records from two copyleft libraries, removed because
their licences cannot be combined with the Apache-2.0 tree:

- `lean-wasm`: [T-Brick/lean-wasm](https://github.com/T-Brick/lean-wasm), GPL-3.0
- `software-foundations-lean`: [PnVDiscord/software-foundations-lean](https://github.com/PnVDiscord/software-foundations-lean), AGPL-3.0

Those copies remain in the git history under their upstream licences and are not covered by Apache-2.0.

## 5. Notices reproduced as their licences require

### MIT

Applies to lean4-cli and to every MIT library in section 2, each with its copyright line above.

```
Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
```

### BSD 3-Clause

Applies to every BSD-3-Clause library in section 2, each with its copyright line above.

```
Redistribution and use in source and binary forms, with or without modification, are permitted provided
that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the
   following disclaimer.
2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and
   the following disclaimer in the documentation and/or other materials provided with the distribution.
3. Neither the name of the copyright holder nor the names of its contributors may be used to endorse or
   promote products derived from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED
WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY
DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
POSSIBILITY OF SUCH DAMAGE.
```

## 6. The obligations these licences carry, and where each is met

| Obligation | Licence | Where it is met |
|---|---|---|
| State significant changes made to the software | Apache-2.0 | Section 3 above; a line at the top of every seeded file that was changed (`scripts/notices.py`) |
| Include the full text of the licence in modified software and in source or object copies | Apache-2.0, BSD-3-Clause, MIT | [LICENSE](LICENSE) is the full Apache-2.0 text; the full MIT and BSD 3-Clause texts are in section 5 |
| Retain the original copyright notices | Apache-2.0, BSD-3-Clause, MIT | Seeded files keep their upstream headers; each library's copyright line is in section 2; each record keeps its source's credit and names its source file at a fixed commit |
| Include the licence notice in all copies or substantial uses | MIT | Section 5, with the copyright line of each MIT library in section 2 |
| Include the `NOTICE` file's attribution notices when distributing | Apache-2.0 | [NOTICE](NOTICE), which reproduces, unchanged, the NOTICE file of every registered library that has one at the commit Tengoku took |

Two things to know about what is covered. `lean-pool` is itself an aggregate of other people's projects: most are
Apache-2.0, some MIT or relicensed by their authors, and its NOTICE (reproduced in [NOTICE](NOTICE)) names the
upstream repository and licence of every one of them. And the release assets carry the same three files, so a copy of
the data or of the compiled tree arrives with them: every monthly dataset release has `LICENSE`,
`LICENSE-THIRD-PARTY.md` and `NOTICE` among its files (attested like the dataset), and every nightly cache release
and the standing top-up release has them next to the compiled parts. Releases published before this change do not.

When a library is registered, do all of this in the same pull request: if its licence is not Apache-2.0, add a row to
section 2 with its copyright line (and its licence text to section 5 if it is not there yet); if its repository has a
NOTICE file at the registered commit, reproduce it in [NOTICE](NOTICE), unchanged, under a heading that names that
commit; when the commit moves, take it again at the new one. The `notices` check of the PR gate checks what each pull
request adds, including that every reproduction it adds or changes is the file's text at the commit it names;
`python3 scripts/check_notices.py` checks the whole tree (add `--upstream` to read the NOTICE files on GitHub and
compare every reproduction with them).
