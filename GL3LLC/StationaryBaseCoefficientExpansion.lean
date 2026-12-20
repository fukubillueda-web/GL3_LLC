import GL3LLC.StationaryFieldFormalEvaluation
import GL3LLC.StationaryActualCoefficientStability

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.StationaryBaseCoefficientExpansion

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryActualCoefficientStability

/-! The existing base-field Teichmuller expansion, transported through a
totally ramified cubic extension. Its remainder and its finite Laurent
coefficients are both obtained from the base-field expansion theorem. -/

variable (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

/-- The scaled base-field polynomial becomes the finite Laurent expression
with the images of its residue coefficients after extending scalars. -/
theorem algebraMap_scaledRingPolynomial_eq_laurent_sum
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (N d : ℕ) (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (p : Polynomial (ResidueField F)) :
    algebraMap F E
        ((ringPolynomialOfPolynomial F N rho p : F) / (rho : F) ^ d) =
      ∑ i : Fin N,
        (teichmuller E (extensionResidueMap F E (p.coeff i.val)) : E) *
          (algebraMap F E (rho : F)) ^ ((i.val : ℤ) - (d : ℤ)) := by
  have hrhoE0 : algebraMap F E (rho : F) ≠ 0 :=
    (map_ne_zero (algebraMap F E)).2 hrho.ne_zero
  rw [scaledRingPolynomial_eq_fin_sum F N d rho p]
  simp only [map_sum, map_mul, map_div₀, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hO := teichmuller_algebraMap_eq_of_residue_char_three
    F E hres hcharE (p.coeff i.val)
  have hfield : algebraMap F E (teichmuller F (p.coeff i.val) : F) =
      (teichmuller E (extensionResidueMap F E (p.coeff i.val)) : E) := by
    have hval := congrArg (fun x : ringOfIntegers E => (x : E)) hO
    simpa using hval
  rw [hfield, zpow_sub₀ hrhoE0]
  simp only [zpow_natCast]

/-- An actual base-field element of order `-d` has a finite Laurent
approximation in the extension, with error depth `3*(R+1-d)`. The witness
records that every residue coefficient comes from the base residue field. -/
theorem exists_base_coefficient_laurent_polynomial
    (hram : ramificationIndex F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ p : Polynomial (ResidueField F), p.natDegree < R + 1 ∧
      algebraMap F E c -
          ∑ i : Fin (R + 1),
            (teichmuller E (extensionResidueMap F E (p.coeff i.val)) : E) *
              (algebraMap F E (rho : F)) ^ ((i.val : ℤ) - (d : ℤ)) ∈
        lattice E (3 * ((R : ℤ) + 1 - (d : ℤ))) := by
  obtain ⟨p, hp, hrem⟩ :=
    exists_cform_coordinate F e he h3F R d hprec rho hrho c hc
  have hmap := algebraMap_sub_mem_lattice_ramification_three
    F E hram c
      ((ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d)
      (((R + 1 : ℕ) : ℤ) - (d : ℤ)) hrem
  rw [algebraMap_scaledRingPolynomial_eq_laurent_sum
    F E hres hcharE (R + 1) d rho hrho p] at hmap
  refine ⟨p, hp, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hmap

/-- Coefficient-array version of the transported finite Laurent expansion,
ready for replacing the image of the norm uniformizer by the cube of the
extension uniformizer. -/
theorem exists_base_coefficient_laurent_expansion
    (hram : ramificationIndex F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ b : Fin (R + 1) → ResidueField E,
      algebraMap F E c -
          ∑ i : Fin (R + 1), (teichmuller E (b i) : E) *
            (algebraMap F E (rho : F)) ^ ((i.val : ℤ) - (d : ℤ)) ∈
        lattice E (3 * ((R : ℤ) + 1 - (d : ℤ))) := by
  obtain ⟨p, _, hrem⟩ := exists_base_coefficient_laurent_polynomial
    F E hram hres hcharE e he h3F R d hprec rho hrho c hc
  exact ⟨fun i => extensionResidueMap F E (p.coeff i.val), hrem⟩

end GL3LLC.StationaryBaseCoefficientExpansion
