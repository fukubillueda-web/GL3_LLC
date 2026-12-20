import GL3LLC.FourierInduction
import GL3LLC.FourierDegreeOne
import GL3LLC.FourierTraceDt

/-!
# Change of variable for local Fourier determinants

The substitution t = T(u) is a totally ramified extension of Laurent
fields of arbitrary degree. A single induction constant suffices for
every inducing character. Taking its ratio for two characters gives
the derivative correction even for a formal series. In degree one
the induction is the original character in the new coordinate.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil FiniteGaloisRepresentations ArtinTraceCharacter
open LaurentEmbedding LaurentEmbedding.Extension

noncomputable section
variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0)

local notation "E" => Extension T hT

/-- D on the actual induced Weil module for the specified embedding. -/
def substitutionD (hd : LaurentSeries.derivative k T ≠ 0)
    (χ : LocalQuasiCharData k⸨X⸩) : ℂ :=
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  inducedD k ψ (Extension T hT) ξ.character

theorem substitutionD_ne_zero (χ : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ T hT hd χ ≠ 0 := by
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  exact inducedD_ne_zero k ψ (Extension T hT) ξ.character

include hψ in
theorem substitution_scalar :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : LocalQuasiCharData k⸨X⸩,
      substitutionD ψ T hT hd χ =
        c * (χ.character (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) * lineD ψ χ := by
  letI := (separable_iff T hT).mpr hd
  let b := Units.mk0 (LaurentSeries.derivative k T) hd
  let d := (unitOrder k⸨X⸩ b).toNat
  let c := (-1:ℂ)^d * (residueCard k⸨X⸩ : ℂ)^((d:ℂ)/2) *
    (CubicInductionConstant.langlandsConstant k⸨X⸩ E (dt k ψ hψ) : ℂ)
  have H (χ : LocalQuasiCharData k⸨X⸩) :
      substitutionD ψ T hT hd χ = c * (χ.character b : ℂ) * lineD ψ χ := by
    let ξ : LocalQuasiCharData (Extension T hT) := χ
    let vb : (Extension T hT)ˣ := b
    let π : (Extension T hT)ˣ := parameterUnit k
    let φ : LocalAddCharData (Extension T hT) := dt k ψ hψ
    let γ := gammaDt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) χ
    have ht : traceAddCharData k⸨X⸩ E (dt k ψ hψ) = scaleAddCharData E φ vb :=
      trace_dt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) T hT hd
    rw [lineD_formula ψ hψ χ γ]
    exact induced_scalar k ψ hψ E (residue T hT) ξ φ rfl vb ht π (parameterUnit_ord k) γ
  refine ⟨c,?_,H⟩
  intro hc
  have h := H (trivialQuasiCharData k⸨X⸩)
  rw [hc,zero_mul,zero_mul] at h
  exact substitutionD_ne_zero ψ T hT hd _ h

omit [Finite k] in
private theorem ratio_value (χ η : ContinuousQuasiChar k⸨X⸩) (a : k⸨X⸩ˣ) :
    ((χ / η) a : ℂ) = (χ a : ℂ) / (η a : ℂ) := by
  change ((χ a / η a : ℂˣ) : ℂ) = _
  rw [Units.val_div_eq_div_val]

include hψ in
/-- Theorem (unified-finite-extension-fourier). -/
theorem finite_extension_fourier (χ η : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ T hT hd χ / substitutionD ψ T hT hd η =
      ((χ.character / η.character) (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) *
        (lineD ψ χ / lineD ψ η) := by
  obtain ⟨c,hc,h⟩ := substitution_scalar ψ hψ T hT hd
  rw [h χ,h η,mul_assoc,mul_assoc c,mul_div_mul_left _ _ hc,← div_mul_div_comm, ratio_value]

section Coordinate

variable (h1 : T.order = 1)

omit [Finite k] in
include h1 hT in
theorem uniformizer_derivative : LaurentSeries.derivative k T ≠ 0 := by
  have hc : T.coeff 1 ≠ 0 := by rw [← h1,Ne,HahnSeries.coeff_order_eq_zero];exact parameter_ne_zero T hT
  intro hz
  have hv := LaurentSupport.derivative_coeff T 0
  rw [hz,HahnSeries.coeff_zero,zero_add,Int.cast_zero,zero_add,one_mul] at hv
  exact hc hv.symm

/-- Pull the multiplicative character back to the series field with
T as its variable. For order one this is a change of coordinate. -/
def coordinate (χ : LocalQuasiCharData k⸨X⸩) : LocalQuasiCharData k⸨X⸩ :=
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  canonicalLocalQuasiCharData _ (pullLine k⸨X⸩ (Extension T hT) ξ.character)

include h1 hψ in
theorem substitution_one (χ : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ T hT hd χ = lineD ψ (coordinate T hT χ) := by
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  let η := coordinate T hT χ
  have he : Module.finrank k⸨X⸩ E = 1 := by rw [degree,h1];rfl
  have hh := degree_one_swan k⸨X⸩ E he ξ.character
  change swan _ _ = swan k⸨X⸩ (lineRep (lift _ η.character)) at hh
  rw [line_swan k⸨X⸩ η] at hh
  rw [substitutionD, inducedD_eq k ψ hψ, degree_one_numerical _ _ he,
    hh, he, Nat.add_comm 1,lineD_eq ψ hψ]
  rfl

include h1 hψ in
/-- Equation (unified-rank-one-coordinate). -/
theorem rank_one_coordinate (χ : LocalQuasiCharData k⸨X⸩) :
    lineD ψ (coordinate T hT χ) / lineD ψ χ =
      (χ.character (Units.mk0 (LaurentSeries.derivative k T)
        (uniformizer_derivative T hT h1)) : ℂ) := by
  have hd' := uniformizer_derivative T hT h1
  let ι := trivialQuasiCharData k⸨X⸩
  have hi : (coordinate T hT ι).conductor = 0 :=
    (canonicalLocalQuasiCharData k⸨X⸩ 1).isConductor.unique ι.isConductor
  have h := finite_extension_fourier ψ hψ T hT hd' χ ι
  rw [substitution_one ψ hψ T hT hd' h1,substitution_one ψ hψ T hT hd' h1,
    lineD_unramified ψ hψ _ hi,show (coordinate T hT ι).character = 1 from rfl,
    show ((1 : ContinuousQuasiChar k⸨X⸩) (parameterUnit k) : ℂ) = 1 from rfl,div_one,show ι.character = 1 from rfl,
    ratio_value,show ((1 : ContinuousQuasiChar k⸨X⸩) (Units.mk0 (LaurentSeries.derivative k T) hd') : ℂ) = 1 from rfl,
    div_one,show lineD ψ ι = 1 from lineD_one ψ hψ,div_one] at h
  exact (div_eq_iff (lineD_ne_zero ψ χ)).mpr h

end Coordinate
end
end GL3LLC.Fourier
