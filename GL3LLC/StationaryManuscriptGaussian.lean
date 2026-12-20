import GL3LLC.StationaryLeadingTrace
import GL3LLC.StationaryGaussianResidue

/-!
# The stationary Gaussian with the manuscript's actual derivative residue

The coefficient D0 is the residue of f'(pi)/pi^(w+2), and aStar is the
residue of the actual leading unit x*pi^S. The identification uses the fixed
base residue-character normalization, not merely its conductor.
-/

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.StationaryManuscriptGaussian

noncomputable def manuscriptGaussian
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (Psi : FiniteAddChar (ResidueField E)) (D0 aStar : ResidueField E) (n : ℕ) : ℂ :=
  letI := residueFieldFintype E
  if Even n then
    (Real.sqrt (residueCard E : ℝ) : ℂ)⁻¹ *
      ∑ z : ResidueField E, Psi ((D0 * aStar / 2) * z ^ 2)
  else 1

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- Both stationary parities have exactly the Gaussian prescribed in the
paper, with the actual derivative residue and leading unit. -/
theorem exists_stationaryGaussian_eq_manuscript
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w S : ℕ) (hSw : w ≤ S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (PsiF : FiniteAddChar (ResidueField F))
    (PsiE : FiniteAddChar (ResidueField E))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ t : ResidueField F, r t = extensionResidueMap F E t)
    (hnormF : ∀ t : ResidueField F,
      (psiF.character (teichmuller F t : F) : ℂ) = PsiF t)
    (hcompat : ∀ t : ResidueField F, PsiE (r t) = PsiF t)
    (x : E) (hx : ord E x = ((-(S : ℤ)) : WithTop ℤ)) :
    ∃ a : ringOfIntegers E,
      (a : E) = x * (pi : E) ^ S ∧ ord E (a : E) = 0 ∧
      residueMap E a ≠ 0 ∧
      StationaryLeadingTrace.leadingDerivativeResidue F E w pi hpi hderiv ≠ 0 ∧
      StationaryGaussianFactor.stationaryGaussian E psiE pi (S - w) x =
        manuscriptGaussian E PsiE
          (StationaryLeadingTrace.leadingDerivativeResidue F E w pi hpi hderiv)
          (residueMap E a) (S - w) := by
  have hD0 := StationaryLeadingTrace.leadingDerivativeResidue_ne_zero F E w pi hpi hderiv
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hcharE : ringChar (ResidueField E) ≠ 2 := by
    have h : ringChar (ResidueField F) = ringChar (ResidueField E) := by
      letI : Algebra (ResidueField F) (ResidueField E) := r.toRingHom.toAlgebra
      exact Algebra.ringChar_eq _ _
    change residueCharacteristic E ≠ 2
    change residueCharacteristic F = residueCharacteristic E at h
    rw [← h, hchar]
    norm_num
  by_cases heven : Even (S - w)
  · obtain ⟨a, ha, hord, ha0, _, hgauss⟩ :=
      StationaryGaussianResidue.exists_stationaryGaussian_residue E psiE w S hSw
        heven hcondE pi hpi h2E hcharE PsiE
        (StationaryLeadingTrace.leadingDerivativeResidue F E w pi hpi hderiv)
        (StationaryLeadingTrace.character_teichmuller_uniformizer_neg_w F E
          hdeg hram hres w pi hpi hderiv psiF hcondF psiE htrace
          PsiF PsiE r hr hnormF hcompat) x hx
    refine ⟨a, ha, hord, ha0, hD0, ?_⟩
    simpa only [manuscriptGaussian, if_pos heven] using hgauss
  · have hord : ord E (x * (pi : E) ^ S) = 0 := by
      rw [ord_mul, hx, ord_pow, ord_uniformizer E hpi]
      norm_cast
      simp
    let a : ringOfIntegers E := ⟨x * (pi : E) ^ S, (mem_lattice_zero_iff E).1 (by
      rw [mem_lattice, hord]
      norm_num)⟩
    have ha0 : residueMap E a ≠ 0 := by
      intro hz
      have hmem := (residueMap_eq_zero_iff E a).1 hz
      change x * (pi : E) ^ S ∈ lattice E 1 at hmem
      rw [mem_lattice, hord] at hmem
      norm_cast at hmem
    refine ⟨a, rfl, hord, ha0, hD0, ?_⟩
    simp only [StationaryGaussianFactor.stationaryGaussian,
      manuscriptGaussian, if_neg heven]

end GL3LLC.StationaryManuscriptGaussian
