import GL3LLC.CubicTraceImage
import GL3LLC.CubicResidueData
import GL3LLC.CubicIwahoriBasis
import GL3LLC.IwahoriTraceDual

/-!
# Positivity of the wild part of the cubic different

In a totally ramified cubic extension of residue characteristic three, the
trace of every integer lies in the base maximal ideal. The exact trace image
then forces the order of the different to be at least three.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWildDifferent

open CubicIwahoriBasis CubicResidueData

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3)

include hdeg hres hchar

/-- A scalar lift has trace three times its value. The difference from the
lift acts by a matrix in the Iwahori radical, also of trace zero modulo p. -/
theorem trace_integral (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (x : E) (hx : x ∈ lattice E 0) : Algebra.trace F E x ∈ lattice F 1 := by
  let u : ringOfIntegers E := ⟨x, (mem_lattice_zero_iff E).mp hx⟩
  let a := (commonResidue F E hdeg hres).symm (residueMap E u)
  let b := teichmuller F a
  have he : residueMap E u = extensionResidueMap F E (residueMap F b) := by
    rw [residueMap_teichmuller, ← commonResidue_apply F E hdeg hres]
    exact ((commonResidue F E hdeg hres).apply_symm_apply _).symm
  have hdiff : x - algebraMap F E (b : F) ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E u
      (algebraMap (ringOfIntegers F) (ringOfIntegers E) b)).mp
    exact he.trans (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) b)
  have ht := IwahoriTraceDual.trace_mem F ((emb_mem_iff F E hdeg hres pi hpi 1 _).mpr hdiff)
  rw [trace_emb, map_sub, Algebra.trace_algebraMap, hdeg, nsmul_eq_mul, Nat.cast_three] at ht
  have hthree : (3 : ResidueField F) = 0 := by
    rw [← Nat.cast_three, ringChar.spec]
    change residueCharacteristic F ∣ 3
    rw [hchar]
  have hb : (3 : F) * (b : F) ∈ lattice F 1 := by
    have h := (residueMap_eq_zero_iff F (((3 : ℕ) : ringOfIntegers F) * b)).mp
      (by rw [map_mul, map_natCast, Nat.cast_three, hthree, zero_mul])
    rwa [Subring.coe_mul, Subring.coe_natCast, Nat.cast_three] at h
  simpa only [sub_add_cancel] using add_mem_lattice F (show Algebra.trace F E x -
    3 * (b : F) ∈ lattice F 1 from ht) hb

variable [Algebra.IsSeparable F E]

theorem three_le_derivative_order (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) (D : ℤ)
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (D : WithTop ℤ)) : 3 ≤ D := by
  by_contra! hlt
  have hone : (1 : F) ∈ Algebra.trace F E '' (lattice E 0 : Set E) := by
    rw [CubicTraceImage.trace_lattice_eq F E hdeg hres pi hpi D hderiv, SetLike.mem_coe,
      mem_lattice, ord_one, ← WithTop.coe_zero, WithTop.coe_le_coe]
    omega
  obtain ⟨x, hx, he⟩ := hone
  have ht := trace_integral F E hdeg hres hchar pi hpi x hx
  rw [he, mem_lattice, ord_one] at ht
  rw [← WithTop.coe_zero, WithTop.coe_le_coe] at ht
  omega

theorem w_pos (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ)) :
    0 < w := by
  have h := three_le_derivative_order F E hdeg hres hchar pi hpi ((w : ℤ) + 2) hderiv
  omega

theorem exists_w (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    ∃ w : ℕ, 0 < w ∧ ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ) := by
  obtain ⟨D, hD⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr
    (CubicDifferent.field_minpoly_derivative_ne_zero F E (pi : E)))
  have h := three_le_derivative_order F E hdeg hres hchar pi hpi D hD.symm
  refine ⟨(D - 2).toNat, by omega, ?_⟩
  rw [← hD, ← WithTop.coe_ofNat, ← WithTop.coe_add, WithTop.coe_eq_coe]
  omega

end GL3LLC.CubicWildDifferent
