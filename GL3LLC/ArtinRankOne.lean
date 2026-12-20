import GL3LLC.ClassicalArtinLocalConstants
import GL3LLC.QuadraticCubicCharacterDelta
import LanglandsFirstMainLemma.Delta.Elementary
import LanglandsFirstMainLemma.Delta.ResidueFormula

/-!
# Rank-one consequences for actual Artin root numbers

The general classical rank-one compatibility is applied to the existing
finite local constants. The trivial value and inverse-pair cancellation
come from FML; the quadratic-extension cubic-order value comes from the
proved Fröhlich–Queyrut application. No further external input is added.
-/

namespace GL3LLC.ArtinRankOne

open LanglandsFirstMainLemma FiniteGaloisRepresentations ClassicalArtinLocalConstants

section Base

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra F L] [Module.Finite F L] [IsGalois F L]

/-- The proved homomorphism property of finite reciprocity preserves
the pointwise cubic-order condition. -/
theorem reciprocityCharacter_cube_eq_one
    (eta : (L ≃ₐ[F] L) →* ℂˣ)
    (heta : ∀ g : L ≃ₐ[F] L, eta g ^ 3 = 1) (u : Fˣ) :
    reciprocityCharacter F L eta u ^ 3 = 1 := by
  have heta' : eta ^ 3 = 1 := by
    apply MonoidHom.ext
    intro g
    exact heta g
  have hp : reciprocityCharacter F L eta ^ 3 = 1 := by
    rw [← map_pow, heta', map_one]
  simpa using DFunLike.congr_fun hp u

/-- The actual trivial line has root number one for every nontrivial
local additive character. -/
@[simp]
theorem rootNumber_line_one (psi : LocalAddCharData F) :
    rootNumber F L psi (lineRep (1 : (L ≃ₐ[F] L) →* ℂˣ)) = 1 := by
  classical
  let chi := canonicalLocalQuasiCharData F
    (reciprocityCharacter F L (1 : (L ≃ₐ[F] L) →* ℂˣ))
  have hdata : chi = trivialQuasiCharData F := by
    apply LocalQuasiCharData.eq_of_character_eq
    change reciprocityCharacter F L 1 = 1
    exact map_one _
  have hcond : chi.conductor = 0 := by rw [hdata]; rfl
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := chi) (ψ := psi)
  apply Units.ext
  change (rootNumber F L psi (lineRep (1 : (L ≃ₐ[F] L) →* ℂˣ)) : ℂ) = 1
  rw [rootNumber_line F L psi 1 Gamma,
    deltaFinite_conductor_zero F chi hcond psi Gamma]
  change (reciprocityCharacter F L 1 (Gamma : Fˣ) : ℂ) = 1
  rw [map_one]
  rfl

/-- The root numbers of a cubic-order line and its inverse cancel.
The value at minus one is simultaneously of order dividing two and three. -/
theorem rootNumber_line_mul_inverse_eq_one
    (psi : LocalAddCharData F) (eta : (L ≃ₐ[F] L) →* ℂˣ)
    (heta : ∀ g : L ≃ₐ[F] L, eta g ^ 3 = 1) :
    rootNumber F L psi (lineRep eta) *
      rootNumber F L psi (lineRep (eta⁻¹)) = 1 := by
  classical
  let chi := canonicalLocalQuasiCharData F (reciprocityCharacter F L eta)
  let chiInv := canonicalLocalQuasiCharData F (reciprocityCharacter F L (eta⁻¹))
  have hcube : chi.character ^ 3 = 1 := by
    apply ContinuousMonoidHom.ext
    intro u
    simpa [chi] using reciprocityCharacter_cube_eq_one F L eta heta u
  have hfinite : IsOfFinOrder chi.character :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hcube⟩
  have hinv : chiInv.character = chi.character⁻¹ :=
    map_inv (reciprocityCharacter F L) eta
  have hsq : chi.character (-1 : Fˣ) ^ 2 = 1 := by
    rw [← map_pow]
    simp
  have hneg : chi.character (-1 : Fˣ) = 1 := by
    have hcu := reciprocityCharacter_cube_eq_one F L eta heta (-1 : Fˣ)
    change chi.character (-1 : Fˣ) ^ 3 = 1 at hcu
    rw [pow_succ, hsq, one_mul] at hcu
    exact hcu
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := chi) (ψ := psi)
  obtain ⟨GammaInv⟩ :=
    AdmissibleGamma.exists_admissible (F := F) (χ := chiInv) (ψ := psi)
  apply Units.ext
  change (rootNumber F L psi (lineRep eta) : ℂ) *
    (rootNumber F L psi (lineRep (eta⁻¹)) : ℂ) = 1
  rw [rootNumber_line F L psi eta Gamma,
    rootNumber_line F L psi (eta⁻¹) GammaInv,
    delta_inverse_pair F chi chiInv hfinite hinv psi Gamma GammaInv, hneg]
  rfl

end Base

/-- A cubic-order character over a quadratic local extension, trivial
on the base under actual reciprocity, has Artin root number one. -/
theorem rootNumber_line_eq_one_of_quadratic_base_trivial
    (F T L : Type) [Field F] [Field T] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
    [Algebra.IsSeparable F T] [Algebra T L] [Module.Finite T L] [IsGalois T L]
    (hdeg : Module.finrank F T = 2) (h2 : (2 : F) ≠ 0)
    (eta : (L ≃ₐ[T] L) →* ℂˣ)
    (heta : ∀ g : L ≃ₐ[T] L, eta g ^ 3 = 1)
    (hbase : ∀ u : Fˣ,
      reciprocityCharacter T L eta (Units.map (algebraMap F T).toMonoidHom u) = 1)
    (psiF : LocalAddCharData F) (psiT : LocalAddCharData T)
    (htrace : ∀ x : T, psiT.character x = psiF.character (Algebra.trace F T x)) :
    rootNumber T L psiT (lineRep eta) = 1 := by
  classical
  let chi := canonicalLocalQuasiCharData T (reciprocityCharacter T L eta)
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := T) (χ := chi) (ψ := psiT)
  apply Units.ext
  change (rootNumber T L psiT (lineRep eta) : ℂ) = 1
  rw [rootNumber_line T L psiT eta Gamma]
  exact QuadraticCubicCharacterDelta.deltaFinite_eq_one_of_cube_eq_one F T hdeg h2
    chi (reciprocityCharacter_cube_eq_one T L eta heta) hbase psiF psiT htrace Gamma

end GL3LLC.ArtinRankOne
