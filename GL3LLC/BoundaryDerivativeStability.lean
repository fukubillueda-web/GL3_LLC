import GL3LLC.BoundaryNormResidues
import GL3LLC.StrictMatrixJets

/-!
# Stability of the normalized derivative residue

The trace of the negative `h`th power of a uniformizer is integral, and
its residue is the normalized derivative digit. The matrix congruence
makes these traces agree modulo the maximal ideal.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (h : ℕ) (hdiff : A.HasDifferent h) (hdiff' : D.HasDifferent h)

/-- An integral trace representing the normalized derivative digit. -/
theorem derivative_digit_trace :
    ∃ t : ringOfIntegers F, (t:F) = Algebra.trace F A.E ((A.pi:A.E)^(-(h:ℤ))) ∧
      A.derivativeDigit h hdiff = residueMap F t := by
  have hx : (A.pi:A.E)^(-(h:ℤ)) ∈ lattice A.E (-(h:ℤ)) := by
    rw [mem_lattice, ord_uniformizer_zpow A.E A.uniformizer]
  have ht : Algebra.trace F A.E ((A.pi:A.E)^(-(h:ℤ))) ∈ lattice F 0 := by
    have he := CubicTraceImage.trace_lattice_eq F A.E A.degree A.res A.pi A.uniformizer
      ((h:ℤ)+2) hdiff (-(h:ℤ))
    rw [show (-(h:ℤ) + ((h:ℤ)+2))/3 = 0 by omega] at he
    change _ ∈ (lattice F 0 : Set F)
    rw [← he]
    exact ⟨_, hx, rfl⟩
  let t : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp ht⟩
  refine ⟨t, rfl, ?_⟩
  have he := A.leading_trace_residue h hdiff 1 t (by
    rw [Subring.coe_one, one_div, ← zpow_natCast, ← zpow_neg])
  rw [map_one, mul_one] at he
  rw [derivativeDigit, he, RingEquiv.symm_apply_apply]

/-- A change of compatible uniformizers of depth `h + 2` preserves the
leading coefficient of the derivative in the common residue field. -/
theorem boundary_derivative_stability (g : Group3 F) (hAD : A.SameAt D g)
    (hc : InIwahoriPower F ((h:ℤ)+2) (A.embed (A.pi:A.E) - D.embedAt g (D.pi:D.E))) :
    A.derivativeDigit h hdiff = D.derivativeDigit h hdiff' := by
  obtain ⟨t, ht, ha⟩ := A.derivative_digit_trace h hdiff
  obtain ⟨u, hu, hd⟩ := D.derivative_digit_trace h hdiff'
  rw [ha, hd, residueMap_eq_residueMap_iff, ht, hu]
  exact A.trace_close D g hAD.layer ((h:ℤ)+1) (by
    rw [show (h:ℤ)+1+1 = h+2 by omega]
    exact hc) (-(h:ℤ)) (by omega)

end GL3LLC.CubicParameter
