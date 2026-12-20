import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace GL3LLC

universe u v w z

section Arithmetic

theorem exact_swan_unit_character_count
    {q m : Nat} (hm : 0 < m) (hq : 1 < q)
    {All Lower Exact : Type u}
    [Fintype All] [Fintype Lower] [Fintype Exact]
    (all_equiv : All ≃ Fin (q - 1) × Fin (q ^ m))
    (lower_equiv : Lower ≃ Fin (q - 1) × Fin (q ^ (m - 1)))
    (exact_lower_decomposition : Exact ⊕ Lower ≃ All) :
    Fintype.card Exact = (q - 1) ^ 2 * q ^ (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hall :
      Fintype.card All = (q - 1) * (q ^ n * q) := by
    rw [Fintype.card_congr all_equiv, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    simp [pow_succ]
  have hlower :
      Fintype.card Lower = (q - 1) * q ^ n := by
    rw [Fintype.card_congr lower_equiv, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    simp
  have hsum0 :
      Fintype.card (Exact ⊕ Lower) = Fintype.card All :=
    Fintype.card_congr exact_lower_decomposition
  have hsum :
      Fintype.card Exact + Fintype.card Lower = Fintype.card All := by
    simpa using hsum0
  have hsum' :
      Fintype.card Exact + (q - 1) * q ^ n =
        (q - 1) * (q ^ n * q) := by
    rw [← hlower, ← hall]
    exact hsum
  have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel (Nat.le_of_lt hq)
  have hcalc :
      (q - 1) * (q ^ n * q) =
        (q - 1) * q ^ n + (q - 1) ^ 2 * q ^ n := by
    calc
      (q - 1) * (q ^ n * q) =
          (q - 1) * (q ^ n * ((q - 1) + 1)) := by rw [hqsub]
      _ = (q - 1) * (q ^ n * (q - 1) + q ^ n) := by
            rw [Nat.mul_add, Nat.mul_one]
      _ = (q - 1) * (q ^ n * (q - 1)) + (q - 1) * q ^ n := by
            rw [Nat.mul_add]
      _ = (q - 1) * q ^ n + (q - 1) ^ 2 * q ^ n := by
            simp only [pow_two]
            ac_rfl
  rw [hcalc] at hsum'
  have hcancel :
      (q - 1) * q ^ n + Fintype.card Exact =
        (q - 1) * q ^ n + (q - 1) ^ 2 * q ^ n := by
    simpa [Nat.add_comm] using hsum'
  have hexact :
      Fintype.card Exact = (q - 1) ^ 2 * q ^ n :=
    Nat.add_left_cancel hcancel
  simpa using hexact

end Arithmetic

end GL3LLC
