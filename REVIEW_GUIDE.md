# Review guide: The d-degree Erdős–Ko–Rado conjecture fails at n = 2k + 1, d = k - 2

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24962960](https://doi.org/10.5281/zenodo.24962960)
- **Source problem:** [arXiv:2407.14091](https://arxiv.org/abs/2407.14091)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 95 | `8b8b193acc62b648f17f22fee59c7f3bb62d217405b5e16969ab78ded96030b5` |
| [`Defs.lean`](Defs.lean) | 50 | `891eff40427e7119f2c1e2a1403e4239711d5886ebbdb2f248953a8662ea36a0` |
| [`comparator.json`](comparator.json) | 15 | `6e89421a4b3ed88ee50e603e61c24091b62ffafd0e5faf76f44b0036c8bb63f0` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `HuangZhang240714091.main_target`
- **Exported answer/definition(s):** `HuangZhang240714091.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace HuangZhang240714091

/-- A family `F` of subsets of `Fin n` is `k`-uniform (`F ⊆ ([n] choose k)`, Section 1, PDF p. 1)
if every member of `F` has cardinality `k`. -/
def IsUniform {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A : Finset (Fin n)⦄, A ∈ F → A.card = k

/-- A family `F` of subsets of `Fin n` is intersecting (Abstract & Section 1, PDF p. 1)
if `A ∩ B ≠ ∅` for all `A, B ∈ F`. -/
def IsIntersecting {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃A B : Finset (Fin n)⦄, A ∈ F → B ∈ F → (A ∩ B).Nonempty

/-- The `S`-degree `d_S(F) = |{T ∈ F : S ⊆ T}|` of a subset `S ⊆ Fin n` in `F`
(Section 1, PDF p. 1). -/
def setDegree {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (F.filter (fun T ↦ S ⊆ T)).card

/-- The minimum `d`-degree `δ_d(F) = min_{|S| = d} d_S(F)` over all `d`-element subsets
`S ⊆ Fin n` (Section 1, PDF p. 1; returns `0` in the vacuous regime `n < d`). -/
def minDegree {n : ℕ} (d : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  if h : ((Finset.univ : Finset (Fin n)).powersetCard d).Nonempty then
    ((Finset.univ : Finset (Fin n)).powersetCard d).inf' h (setDegree F)
  else
    0

/-- The `1`-star centered at `v : Fin n` (`{A ∈ ([n] choose k) : v ∈ A}`, Section 1 & Section 2,
PDF pp. 1–2). -/
def oneStar {n : ℕ} (k : ℕ) (v : Fin n) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A ↦ v ∈ A)

/-- Conjecture 4.1 (`\label{main_conj}`) of Huang and Zhang (*J. Combin. Theory Ser. A* 221 (2026),
106163; `arXiv:2407.14091v1`, Section 4, PDF p. 8): for every `k > d ≥ 0` and `n ≥ 2k + 1`, every
`k`-uniform intersecting family `F` on `Fin n` has `δ_d(F) ≤ Nat.choose (n - d - 1) (k - d - 1)`. -/
def DDegreeEKRConjecture : Prop :=
  ∀ (n k d : ℕ), d < k → 2 * k + 1 ≤ n →
    ∀ (F : Finset (Finset (Fin n))),
      IsUniform k F → IsIntersecting F →
        minDegree d F ≤ Nat.choose (n - d - 1) (k - d - 1)

/-- Anchor 1 (Section 1, PDF p. 1): `δ_0(F) = |F|`, and for every `d ≤ n`, `δ_d(F) ≤ B` iff
some `d`-element subset `S ⊆ Fin n` has `d_S(F) ≤ B`. -/
theorem sanity_minDegree_zero_and_le_iff {n : ℕ} (F : Finset (Finset (Fin n))) :
    minDegree 0 F = F.card ∧
      ∀ {d B : ℕ}, d ≤ n →
        (minDegree d F ≤ B ↔ ∃ S : Finset (Fin n), S.card = d ∧ setDegree F S ≤ B) := by
  sorry

/-- Anchor 2 (Section 1 & Section 4, PDF pp. 1–2 & p. 8): for all `d < k`, `n ≥ 2k + 1`, and
`v : Fin n`, the `1`-star `oneStar k v` is `k`-uniform, intersecting, and attains the exact bound
`δ_d(oneStar k v) = Nat.choose (n - d - 1) (k - d - 1)`. -/
theorem sanity_oneStar_extremal {n k d : ℕ} (hdk : d < k) (hn : 2 * k + 1 ≤ n) (v : Fin n) :
    IsUniform k (oneStar k v) ∧
      IsIntersecting (oneStar k v) ∧
        minDegree d (oneStar k v) = Nat.choose (n - d - 1) (k - d - 1) := by
  sorry

/-- Anchor 3 (Section 1, PDF p. 2): at `n = 2k` (`(n, k, d) = (6, 3, 2)`), the `2-(6, 3, 2)` design
is a `3`-uniform intersecting family with `δ_2(F) = 2 > 1 = Nat.choose (6 - 2 - 1) (3 - 2 - 1)`,
certifying that `n ≥ 2k + 1` in Conjecture 4.1 cannot be relaxed to `n ≥ 2k`. -/
theorem sanity_design_6_3_2_at_2k :
    ∃ F : Finset (Finset (Fin 6)),
      IsUniform 3 F ∧
        IsIntersecting F ∧
          minDegree 2 F = 2 ∧
            Nat.choose (6 - 2 - 1) (3 - 2 - 1) < minDegree 2 F := by
  sorry

/-- Anchor 4 (Section 4, PDF p. 8): at `(n, k, d) = (7, 3, 2)` (`n = 2k + 1`), the Fano plane is
a `3`-uniform intersecting family not contained in any `1`-star (`∀ v, ∃ A ∈ F, v ∉ A`) that still
attains `δ_2(F) = 1 = Nat.choose (7 - 2 - 1) (3 - 2 - 1)`. -/
theorem sanity_fano_7_3_2_nonstar_tight :
    ∃ F : Finset (Finset (Fin 7)),
      IsUniform 3 F ∧
        IsIntersecting F ∧
          (∀ v : Fin 7, ∃ A ∈ F, v ∉ A) ∧
            minDegree 2 F = Nat.choose (7 - 2 - 1) (3 - 2 - 1) := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then DDegreeEKRConjecture else ¬ DDegreeEKRConjecture := by
  sorry

end HuangZhang240714091
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ DDegreeEKRConjecture (with answer := false), exhibiting (n, k, d) = (4003, 2001, 1999) with d < k and 2k + 1 <= n together with a k-uniform intersecting family F on Fin 4003 satisfying minDegree 1999 F > Nat.choose 2003 1. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The entire proof of Theorem 1 (disproof of Conjecture 4.1 at (n, k, d) = (4003, 2001, 1999)), including the symmetric Lovász Local Lemma on finite product probability spaces (LocalLemma.lean), both LLL existence lemmas for G and D at m = 2000 (Existence.lean), and the three-layer composite family construction and degree bounds (CompositeFamily.lean), is fully mechanized in Lean 4 using only standard axioms.
- **Statement divergences from source paper:** None; formalizes verbatim Conjecture 4.1 of arXiv:2407.14091 (J. Combin. Theory Ser. A 221 (2026), 106163) and proves the exact (n, k, d) = (4003, 2001, 1999) counterexample from the Research Note.

## 3. Proof architecture and module map

Defs.lean defines IsUniform, IsIntersecting, setDegree, minDegree, and DDegreeEKRConjecture (matching Challenge.lean). LocalLemma.lean proves the symmetric Lovász Local Lemma on finite rational uniform product spaces together with elementary factorial, binomial-tail, and dependency-degree bounds. CompositeFamily.lean constructs the three-layer family compositeFamily D G on Fin (2*m + 3) and proves compositeFamily_counterexample (Proposition 3: intersecting and minimum (m-1)-degree >= m + 4 under (C1), (C2), (D0), (D2)). Existence.lean proves exists_covering_G (Lemma 4) and exists_colouring_D (Lemma 6) at m = 2000 via two applications of lovasz_local_lemma. Solution.lean combines these to prove ¬ DDegreeEKRConjecture (HuangZhang240714091.main_target with answer := false).

Total Lean source: **6 modules** (**2,146 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 95 | `IsUniform` (L15), `IsIntersecting` (L20), `setDegree` (L25), `minDegree` (L30), `oneStar` (L38), `DDegreeEKRConjecture` (L44), +6 more |
| [`CompositeFamily.lean`](CompositeFamily.lean) | 500 | Superset counting in `powersetCard` — `setDegree_powersetCard_univ` (L21), `disjSumEmb` (L60), `disjSumEmb_apply` (L72), `liftSet` (L75), `liftSet_apply` (L80), `compLayer` (L83), +22 more |
| [`Defs.lean`](Defs.lean) | 50 | `IsUniform` (L15), `IsIntersecting` (L20), `setDegree` (L25), `minDegree` (L30), `oneStar` (L38), `DDegreeEKRConjecture` (L44) |
| [`Existence.lean`](Existence.lean) | 875 | Observation 1: Forbidden supersets under bounded local multiplicity — `Forbidden` (L18), `not_forbidden_iff` (L26), `card_forbidden_supersets_le` (L31), `card_nonforbidden_supersets_ge` (L68), `prob_forall_ne_zero` (L93), `prob_forall_eq_zero` (L130), +28 more |
| [`LocalLemma.lean`](LocalLemma.lean) | 598 | Canonical predicate counting and rational uniform probability on finite types — `countPred` (L26), `countPred_eq_filter_card` (L29), `countPred_true` (L36), `countPred_mono` (L40), `countPred_pos_iff` (L50), `prob` (L61), +23 more |
| [`Solution.lean`](Solution.lean) | 28 | `answer` (L10), `not_dDegreeEKRConjecture_of_eq` (L12), `main_target` (L23) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install gmpy2`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms HuangZhang240714091.main_target'
```
