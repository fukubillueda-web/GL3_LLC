import GL3LLC.StationaryTameTwist
import LanglandsFirstMainLemma.Ramification.UnramifiedCompatibility

/-!
# Actual norm residues in the totally ramified cubic setting

The principal-unit norm bound is the proved non-Galois cubic bound.
Splitting an integral unit into a base Teichmuller lift and a principal
unit then computes its actual norm residue. Nonunits are included by the
exact norm-order formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicNormResidue

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]

omit [Module.Free F E] in
/-- At residue degree one, the actual field norm of a uniformizer is a
uniformizer. No Galois or derivative hypothesis is needed. -/
theorem norm_uniformizer (hres : residueDegree F E = 1)
    (pi : E) (hpi : (ValuativeRel.valuation E).IsUniformizer pi) :
    (ValuativeRel.valuation F).IsUniformizer (Algebra.norm F pi) := by
  rw [← ord_eq_one_iff_isUniformizer F, ord_norm, hres, one_nsmul,
    ord_uniformizer E hpi]

variable [Algebra.IsSeparable F E]

/-- The non-Galois cubic norm sends the first principal-unit layer to
the first principal-unit layer, under the actual derivative-order data. -/
theorem norm_unitFiltration_one
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (u : Eˣ) (hu : u ∈ unitFiltration E 1) :
    normUnits F E u ∈ unitFiltration F 1 := by
  have hram : ramificationIndex F E = 3 := by
    have h := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdeg, hres, mul_one] at h
    exact h.symm
  exact StationaryTameTwist.norm_unitFiltration_one_of_trace_depth F E
    hdeg hram hres hchar w 1 (by norm_num) (by omega) pi hpi hderiv u hu

/-- The residue of the actual integral norm is the cube of the base-field
residue coordinate. In particular this holds for every integral unit. -/
theorem integralNorm_residue_eq_cube
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (a : ringOfIntegers E) :
    residueMap F (integralNorm F E a) = (r.symm (residueMap E a)) ^ 3 := by
  by_cases ha : residueMap E a = 0
  · rw [ha, map_zero, zero_pow (by decide : 3 ≠ 0)]
    apply (residueMap_eq_zero_iff F _).2
    rw [coe_integralNorm, mem_lattice, ord_norm, hres, one_nsmul]
    exact (residueMap_eq_zero_iff E a).1 ha
  · let t : ringOfIntegers F := teichmuller F (r.symm (residueMap E a))
    let b : ringOfIntegers E := algebraMap (ringOfIntegers F) (ringOfIntegers E) t
    have hab : residueMap E a = residueMap E b := by
      calc
        residueMap E a = extensionResidueMap F E (residueMap F t) := by
          simp only [t, residueMap_teichmuller, ← hr]
          exact (r.apply_symm_apply _).symm
        _ = residueMap E b :=
          Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
            (ValuativeRel.valuation F) (ValuativeRel.valuation E) t
    have hb : IsUnit b := (IsLocalRing.residue_ne_zero_iff_isUnit b).1 (hab ▸ ha)
    let u : ringOfIntegers E := a * ↑hb.unit⁻¹
    have hu : residueMap E u = 1 := by
      dsimp only [u]
      rw [map_mul, map_units_inv, hb.unit_spec, ← hab]
      exact mul_inv_cancel₀ ha
    have hfactor : a = b * u := by
      dsimp only [u]
      calc
        a = a * 1 := (mul_one _).symm
        _ = a * (b * ↑hb.unit⁻¹) := by rw [hb.mul_val_inv]
        _ = b * (a * ↑hb.unit⁻¹) := by ring
    have hudiff : (u : E) - 1 ∈ lattice E 1 := by
      apply (residueMap_eq_residueMap_iff E u 1).1
      simpa only [map_one] using hu
    let v : Eˣ := principalUnitOf E 0 ((u : E) - 1) hudiff
    have hv : (v : E) = (u : E) := by simp [v]
    have hnormv := norm_unitFiltration_one F E hdeg hres hchar w pi hpi hderiv
      v (principalUnitOf_mem E 0 _ hudiff)
    have hnormDiff : Algebra.norm F (u : E) - 1 ∈ lattice F 1 := by
      have h := (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 (normUnits F E v)).1 hnormv
      simpa only [coe_normUnits, hv, norm_apply, Nat.zero_add, Nat.cast_one] using h
    have hresnormu : residueMap F (integralNorm F E u) = 1 := by
      have h := (residueMap_eq_residueMap_iff F (integralNorm F E u) 1).2
        (by simpa only [coe_integralNorm, Subring.coe_one] using hnormDiff)
      simpa only [map_one] using h
    have hnormDecomp : integralNorm F E a = t ^ 3 * integralNorm F E u := by
      apply Subtype.ext
      rw [coe_integralNorm]
      have hfactorField : (a : E) = algebraMap F E (t : F) * (u : E) :=
        congrArg (fun x : ringOfIntegers E => (x : E)) hfactor
      rw [hfactorField, map_mul, Algebra.norm_algebraMap, hdeg]
      simp only [Subring.coe_mul, Subring.coe_pow, coe_integralNorm]
    rw [hnormDecomp, map_mul, map_pow, hresnormu, mul_one]
    exact congrArg (fun z : ResidueField F => z ^ 3) (residueMap_teichmuller F _)

end GL3LLC.CubicNormResidue
