import GL3LLC.WittStandard
import GL3LLC.WittDeformationTerm
import GL3LLC.CubicWeilComparison

/-!
# The twist coefficient of a Laurent character

Writing the negative Witt differential relative to `dt/t` supplies both
the quadratic logarithm and its linear restriction. The coefficient is
zero in the tame case, irrespective of the chosen representative.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open WittPolar

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}
  (ν : ContinuousQuasiChar k⸨X⸩) (a : WittPolar.Vector k n)

/-- Coefficient of the negative differential relative to `dt/t` for wild
characters, extended by zero for tame characters. -/
def twistCoefficient : k⸨X⸩ :=
  if 0 < sw ν then -HahnSeries.single 1 1 * D a else 0

omit [CharP k 3] in
theorem twistCoefficient_tame (ht : sw ν = 0) : twistCoefficient ν a = 0 := by
  simp [twistCoefficient, ht]

omit [CharP k 3] in
theorem twistCoefficient_wild (hd : 0 < sw ν) :
    twistCoefficient ν a = -HahnSeries.single 1 1 * D a :=
  if_pos hd

omit [CharP k 3] in
theorem twistCoefficient_ord (hd : 0 < sw ν)
    (ho : ord k⸨X⸩ (D a) = ↑(-(sw ν : ℤ) - 1)) :
    ord k⸨X⸩ (twistCoefficient ν a) = ↑(-(sw ν : ℤ)) := by
  rw [twistCoefficient_wild ν a hd, ord_mul, ord_neg, laurent_ord_monomial, ho,
    ← WithTop.coe_add, add_sub_cancel]

/-- The order and the two formulas use only filtration, agreement on
principal units and the order of the differential in the wild case. -/
theorem linearizes_of_fil (hf : Fil (sw ν) a) (hr : Represents a ν)
    (ho : 0 < sw ν → ord k⸨X⸩ (D a) = ↑(-(sw ν : ℤ) - 1)) :
    CubicWeil.Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData k⸨X⸩ ν)
      (twistCoefficient ν a) := by
  unfold CubicWeil.Linearizes
  dsimp only
  by_cases hd : 0 < sw ν
  · refine ⟨Or.inr ⟨hd, twistCoefficient_ord ν a hd (ho hd)⟩, ?_, ?_⟩
    · intro u hu
      have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice _ _ _).mp hu
      rw [twistCoefficient_wild ν a hd, neg_mul, neg_mul]
      exact tame_unit_log a _ hf hf.exp_evaluation ν hr (sw ν / 3 + 1)
        (by omega) _ hx u (add_sub_cancel 1 (u : k⸨X⸩)).symm
    · intro u hu
      have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice _ _ _).mp hu
      rw [twistCoefficient_wild ν a hd, neg_mul, neg_mul]
      exact ((represents_iff a ν).mp hr _ (unitFiltration_antitone _ (by omega) hu)).trans
        (unit_linear a _ hf hf.exp_evaluation (sw ν / 2 + 1)
          (by omega) _ hx u (add_sub_cancel 1 (u : k⸨X⸩)).symm)
  have ht : sw ν = 0 := by omega
  have h := ((canonicalLocalQuasiCharData k⸨X⸩ ν).trivialOnUnitFiltration_iff 1).mpr
    (by unfold sw at ht; omega)
  refine ⟨Or.inl ⟨ht, twistCoefficient_tame ν a ht⟩, ?_, ?_⟩ <;>
    intro u hu <;>
    rw [twistCoefficient_tame ν a ht, zero_mul, ContinuousAddChar.map_zero_eq_one] <;>
    exact h _ (unitFiltration_antitone _ (by omega) hu)

/-- A standard polar representative provides the required order automatically. -/
theorem linearizes_of_standard (ha : Standard a) (hr : Represents a ν) :
    CubicWeil.Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData k⸨X⸩ ν)
      (twistCoefficient ν a) :=
  linearizes_of_fil ν a ((fil_iff_weight_le _ _).mpr (hr.weight_eq ha).le) hr
    (fun hd => ord_D a _ ha (hr.weight_eq ha).symm hd)

omit [CharP k 3] in
/-- Extension of the coefficient field preserves the coefficient whenever
it preserves the Swan conductor. -/
theorem twistCoefficient_map {K : Type} [Field K] [Finite K] (f : k →+* K)
    (μ : ContinuousQuasiChar K⸨X⸩) (hμ : sw μ = sw ν) :
    twistCoefficient μ (mapW (n+1) (WittLift.map f) a) = WittLift.map f (twistCoefficient ν a) := by
  rw [twistCoefficient, twistCoefficient, hμ]
  split
  · rw [← relativeD_eq_D, relativeD_map, relativeD_eq_D, map_mul, map_neg]
    congr 2
    ext j
    rw [WittLift.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split <;> simp
  exact (map_zero _).symm

end
end GL3LLC.Fourier
