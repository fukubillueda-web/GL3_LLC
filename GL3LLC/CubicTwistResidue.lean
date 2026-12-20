import GL3LLC.CubicDeepStationary

/-!
# Leading residues of the twisted cubic parameter

For the scalar-dominated branch we compute the norm of c times pi^(3d)
and use injectivity of Frobenius on the common residue field. This works
in both characteristics without a mixed-characteristic norm estimate.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicTwistResidue

open CubicResidueData CubicStationaryArithmetic

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E]

/-- Scale an element of order -n to an integral unit. -/
def leadingUnit (pi : ringOfIntegers F)
    (hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F))
    (n : ℕ) (x : F) (hx : ord F x = ((-(n : ℤ)) : WithTop ℤ)) :
    ringOfIntegers F :=
  ⟨x * (pi : F) ^ n, (mem_lattice_zero_iff F).1 (by
    rw [mem_lattice, ord_mul, hx, ord_pow, ord_uniformizer F hpi]
    norm_cast
    simp)⟩

theorem scaled_mem (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (n s : ℕ) (hlt : n < s)
    (x : E) (hx : ord E x = ((-(n : ℤ)) : WithTop ℤ)) :
    x * (pi : E) ^ s ∈ lattice E 1 := by
  rw [mem_lattice, ord_mul, hx, ord_pow, ord_uniformizer E hpi]
  change ((1 : ℤ) : WithTop ℤ) ≤ (((-(n : ℤ)) : ℤ) : WithTop ℤ) + s • ((1 : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe]
  simp only [nsmul_eq_mul, mul_one]
  omega

theorem scalar_order (hram : ramificationIndex F E = 3)
    (d : ℕ) (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ord E (algebraMap F E c) = ((-((3 * d : ℕ) : ℤ)) : WithTop ℤ) := by
  rw [ord_algebraMap F E, hram, hc]
  change (3 : ℕ) • (((-(d : ℤ)) : ℤ) : WithTop ℤ) =
    (((-((3*d : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_nsmul]
  congr 1
  simp

theorem leading_residue_core (hram : ramificationIndex F E = 3)
    (m d : ℕ) (hlt : 3 * d < m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (beta : E) (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (c : F) (hc : (d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ)))
    (a : ringOfIntegers E)
    (ha : (a : E) = (beta + algebraMap F E c) * (pi : E) ^ S m d) :
    residueMap E a = residueMap E (leadingUnit E pi hpi m beta hbeta) := by
  apply (residueMap_eq_residueMap_iff E _ _).2
  change (a : E) - beta * (pi : E) ^ m ∈ lattice E 1
  rw [ha, S, max_eq_left hlt.le, add_mul, add_sub_cancel_left]
  rcases hc with ⟨_, rfl⟩ | ⟨_, hc⟩
  · simp
  · exact scaled_mem E pi hpi _ _ hlt _ (scalar_order F E hram d c hc)

variable [Module.Finite F E] [Algebra.IsSeparable F E]

theorem leading_residue_scalar
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m d w : ℕ) (hlt : m < 3 * d)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (beta : E) (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (a : ringOfIntegers E)
    (ha : (a : E) = (beta + algebraMap F E c) * (pi : E) ^ S m d) :
    (commonResidue F E hdeg hres).symm (residueMap E a) =
      residueMap F (leadingUnit F (integralNorm F E pi)
        (by rw [coe_integralNorm]; exact CubicNormResidue.norm_uniformizer F E hres _ hpi)
        d c hc) := by
  letI : CharP (ResidueField F) 3 := by
    have hc' : ringChar (ResidueField F) = 3 := hchar
    exact hc' ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  have hpiF : (ValuativeRel.valuation F).IsUniformizer (integralNorm F E pi : F) := by
    rw [coe_integralNorm]
    exact CubicNormResidue.norm_uniformizer F E hres _ hpi
  let b := leadingUnit E pi hpi (3*d) (algebraMap F E c)
    (scalar_order F E (ramification_three F E hdeg hres) d c hc)
  let t := leadingUnit F (integralNorm F E pi) hpiF d c hc
  have hab : residueMap E a = residueMap E b := by
    apply (residueMap_eq_residueMap_iff E _ _).2
    change (a : E) - algebraMap F E c * (pi : E) ^ (3*d) ∈ lattice E 1
    rw [ha, S, max_eq_right hlt.le, add_mul, add_sub_cancel_right]
    exact scaled_mem E pi hpi _ _ hlt beta hbeta
  have hnorm : integralNorm F E b = t ^ 3 := by
    apply Subtype.ext
    rw [coe_integralNorm, Subring.coe_pow]
    change Algebra.norm F (algebraMap F E c * (pi : E) ^ (3*d)) =
      (c * (integralNorm F E pi : F) ^ d) ^ 3
    rw [map_mul, map_pow, Algebra.norm_algebraMap, hdeg, coe_integralNorm, mul_pow,
      ← pow_mul, Nat.mul_comm 3 d]
  rw [hab]
  apply (frobenius (ResidueField F) 3).injective
  change _ ^ 3 = residueMap F t ^ 3
  rw [← CubicNormResidue.integralNorm_residue_eq_cube F E hdeg hres hchar w pi hpi
    hderiv _ (commonResidue_apply F E hdeg hres) b, hnorm, map_pow]

end GL3LLC.CubicTwistResidue
