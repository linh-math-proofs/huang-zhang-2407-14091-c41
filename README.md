# The d-degree Erdős–Ko–Rado conjecture fails at n = 2k + 1, d = k - 2

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24962959](https://doi.org/10.5281/zenodo.24962959)  
**Source Problem:** [arXiv:2407.14091](https://arxiv.org/abs/2407.14091)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](proof-overview.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41/raw/main/proof-overview.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41/raw/main/NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24962959)

Huang and Zhang (J. Combin. Theory Ser. A 221 (2026), 106163; arXiv:2407.14091) conjectured (Conjecture 4.1) that for all k > d >= 0 and n >= 2k + 1, every intersecting family F of k-subsets of [n] has minimum d-degree delta_d(F) <= C(n - d - 1, k - d - 1). We disprove this for (n, k, d) = (4003, 2001, 1999), i.e., for n = 2k + 1 and d = k - 2. Namely, there is an intersecting family F of 2001-subsets of [4003] with delta_1999(F) >= 2004 > 2003 = C(2003, 1). The family is not explicit, as it is constructed using two auxiliary set systems which are shown to exist via two applications of the Lovász Local Lemma. In addition to the self-contained proof in the note, the main theorem is machine-checked in Lean 4 using only standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (2,146 lines total), including the 95-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (95 lines, SHA-256 `8b8b193acc62b648…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `HuangZhang240714091.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `HuangZhang240714091.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `HuangZhang240714091.IsUniform` | k-uniformity: every member A in F has cardinality card(A) = k |
| `HuangZhang240714091.IsIntersecting` | Intersecting family: A ∩ B ≠ ∅ for all A, B in F |
| `HuangZhang240714091.setDegree` | S-degree d_S(F) = #{T in F : S ⊆ T} |
| `HuangZhang240714091.minDegree` | Minimum d-degree delta_d(F) = min_{card(S)=d} d_S(F) |
| `HuangZhang240714091.DDegreeEKRConjecture` | Huang–Zhang Conjecture 4.1: for all k > d >= 0, n >= 2k + 1, and k-uniform intersecting F on [n], delta_d(F) <= C(n - d - 1, k - d - 1) |
| `HuangZhang240714091.lovasz_local_lemma` | Symmetric Lovász Local Lemma on finite product probability spaces (Section 3) |
| `HuangZhang240714091.compositeFamily` | Three-layer composite family F(D, G) = F_1 ∪ F_2 ∪ F_3 on [2m + 3] = Y ⊔ X (Section 2) |
| `HuangZhang240714091.compositeFamily_counterexample` | Proposition 3: conditions (C1), (C2), (D0), (D2) imply F(D, G) is intersecting with delta_{m-1}(F) >= m + 4 |
| `HuangZhang240714091.exists_covering_G` | Lemma 4: LLL existence of covering/bounded-multiplicity family G at m = 2000, Q = 60000, L = 150 |
| `HuangZhang240714091.exists_colouring_D` | Lemma 6: LLL existence of forbidden-free, complement-free family D with d_E(D) >= 668 at m = 2000 |
| `HuangZhang240714091.main_target` | Theorem 1: negative resolution of Huang–Zhang Conjecture 4.1 (¬ DDegreeEKRConjecture with answer := false) |

**Scope:** Proves ¬ DDegreeEKRConjecture (with answer := false), exhibiting (n, k, d) = (4003, 2001, 1999) with d < k and 2k + 1 <= n together with a k-uniform intersecting family F on Fin 4003 satisfying minDegree 1999 F > Nat.choose 2003 1. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The entire proof of Theorem 1 (disproof of Conjecture 4.1 at (n, k, d) = (4003, 2001, 1999)), including the symmetric Lovász Local Lemma on finite product probability spaces (LocalLemma.lean), both LLL existence lemmas for G and D at m = 2000 (Existence.lean), and the three-layer composite family construction and degree bounds (CompositeFamily.lean), is fully mechanized in Lean 4 using only standard axioms.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `8b8b193acc62b648…`, `Defs.lean` `891eff40427e7119…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install gmpy2`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install gmpy2`.

```bash
git clone https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41
cd huang-zhang-2407-14091-c41
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms HuangZhang240714091.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install gmpy2
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`CompositeFamily.lean`](CompositeFamily.lean), [`Existence.lean`](Existence.lean), [`LocalLemma.lean`](LocalLemma.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_huang_zhang_2407_14091_c41,
  author       = {Linh V. H. Le},
  title        = {The d-degree Erdős–Ko–Rado conjecture fails at n = 2k + 1, d = k - 2},
  year         = {2026},
  doi          = {10.5281/zenodo.24962959},
  url          = {https://doi.org/10.5281/zenodo.24962959}
}
```
