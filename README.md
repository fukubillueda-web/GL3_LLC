# Local constructions for the local Langlands correspondence for GL₃

Fukuhiro Ueda

A Lean 4 formalization of the local constructions for GL₃ over nonarchimedean local fields, in mixed and equal characteristic.

## Paper and guide

| Document | PDF | TeX source |
|---|---|---|
| Local constructions for the local Langlands correspondence for GL₃ | [Paper · 106 pages](GL3_local.pdf) | [GL3_local.tex](references/GL3_local.tex) |
| Classical inputs to the local correspondence for GL₃ | [Guide · 33 pages](GL3_classical_inputs.pdf) | [GL3_classical_inputs.tex](references/GL3_classical_inputs.tex) |

The [paper-to-Lean source map](SOURCE_MAP.md) links each of the 101 manuscript entries to the formal development. The guide describes the external results, gives references and identifies the Lean files and declarations that use them.

## Main results

- [Main theorem](GL3LLC/LocalGeneralClassification.lean#L172) — `GL3LLC.Full.General.Proper.main`, using the characterization of supercuspidals by proper parabolic induction.
- [Theorem 17.1](GL3LLC/LocalSupercuspidal.lean#L91) — `GL3LLC.RankThree.Direct.supercuspidal`, the supercuspidal correspondence.
- [Theorem 18.4](GL3LLC/LocalFull.lean#L97) — `GL3LLC.PureLocal.Full.full_GL3_correspondence`, the correspondence for all three-dimensional Frobenius-semisimple Weil–Deligne parameters.

The proofs are conditional on explicit external mathematical inputs. The [verification register](GL3LLC/LocalVerification.lean) checks 707 distinct declarations. Of the 258 external inputs in the register, 192 occur in the dependencies of Theorem 18.4. These counts exclude Lean’s three foundational axioms. Several inputs may express parts of a single classical result or fix a normalization. The guide explains this distinction.

## Build

```bash
git clone https://github.com/fukubillueda-web/GL3_LLC.git
cd GL3_LLC
git checkout v1.0.0
lake exe cache get
lake build
lake env leanchecker --fresh GL3LLC.LocalVerification
```

The project uses Lean **4.32.2** and Mathlib **`905b95818eb32af7874a58b427f50c1711a5e96c`**. Lake fetches [SML](https://github.com/fukubillueda-web/epsilon_SML/tree/5b55d3f6e7c053f733afb1be523e532d212d94d0) and its [FML dependency](https://github.com/fukubillueda-web/epsilon_FML/tree/b91ad93900a5e6d9207a4e6166ac94bb3bbcf3ed) at the revisions in [lake-manifest.json](lake-manifest.json).

To inspect the formal statements and the assumptions of the full correspondence, run the following in a Lean file in the project.

```lean
import GL3LLC.LocalVerification

#check GL3LLC.Full.General.Proper.main
#check GL3LLC.RankThree.Direct.supercuspidal
#check GL3LLC.PureLocal.Full.full_GL3_correspondence
#print axioms GL3LLC.PureLocal.Full.full_GL3_correspondence
```

## Citation and license

See [CITATION.cff](CITATION.cff). The source is distributed under the [Apache License 2.0](LICENSE).
