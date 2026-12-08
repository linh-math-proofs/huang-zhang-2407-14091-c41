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
