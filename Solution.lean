module
public import Defs
public import CompositeFamily
public import Existence

@[expose] public section

namespace HuangZhang240714091

def answer : Bool := false

lemma not_dDegreeEKRConjecture_of_eq (m : ℕ) (hm : m = 2000) : ¬ DDegreeEKRConjecture := by
  intro hconj
  obtain ⟨G, hG_unif, hG_cov, hG_mult⟩ := exists_covering_G m 59999 150 hm rfl rfl
  obtain ⟨D, hD_unif, hC1, hC2, hD0⟩ := exists_colouring_D m 150 668 hm rfl rfl G hG_unif hG_mult
  rcases compositeFamily_counterexample (m := m) (t₀ := 668)
    (by omega) (by omega) (by omega) hD_unif hG_unif hC1 hC2 hD0 hG_cov with
    ⟨hF_unif, hF_inter, hF_deg⟩
  have hle := hconj (2 * m + 3) (m + 1) (m - 1) (by omega) (by omega)
    (compositeFamily D G) hF_unif hF_inter
  omega

theorem main_target :
    if answer then DDegreeEKRConjecture else ¬ DDegreeEKRConjecture := by
  change ¬ DDegreeEKRConjecture
  exact not_dDegreeEKRConjecture_of_eq 2000 rfl

end HuangZhang240714091
