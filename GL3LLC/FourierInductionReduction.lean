import GL3LLC.FourierChange
import GL3LLC.FourierExactInvariants

/-!
# Numerical induction for totally ramified Laurent substitutions

The trace of the differential supplies the different and the scaling
factor. The rank-one identity is an explicit hypothesis. Only the final
comparison needs the Fourier ratio for the two inducing characters.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant ArtinTraceCharacter FiniteGaloisRepresentations
open LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

section Induction

variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k⸨X⸩ E] [ValuativeExtension k⸨X⸩ E] [Module.Finite k⸨X⸩ E]
  [Algebra.IsSeparable k⸨X⸩ E]

local notation "F" => k⸨X⸩

variable (hr : residueDegree k⸨X⸩ E = 1) (ξ : LocalQuasiCharData E)
  (φ : LocalAddCharData E) (hφ : φ.conductor = 0) (b : Eˣ)
  (hb : traceAddCharData k⸨X⸩ E (dt k ψ hψ) = scaleAddCharData E φ b)

local notation "R" => induced F E ξ.character

include hr hφ hb in
private theorem induced_numerical_scalar (π : Eˣ) (hπ : ord E (π:E) = 1)
    (γ : AdmissibleGamma E ξ φ) :
    let d := (unitOrder E b).toNat
    (-1:ℂ)^(Module.finrank F E + swan F R) * numerical F R (dt k ψ hψ) (atParameter k) =
      ((-1:ℂ)^d * (residueCard F : ℂ)^((d:ℂ)/2) * (langlandsConstant F E (dt k ψ hψ):ℂ)) *
        (ξ.character b:ℂ) * ((-1:ℂ)^(ξ.conductor - 1 + 1) *
          ((residueCard E:ℂ)^((ξ.conductor:ℂ)/2) * deltaFinite ξ φ γ *
            (if ξ.conductor = 0 then -(ξ.character π:ℂ) else 1))) := by
  intro d
  obtain ⟨ha,ht⟩ := induced_exponents k ψ hψ E hr ξ φ hφ b hb
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma E ξ (traceAddCharData F E (dt k ψ hψ))) :=
    AdmissibleGamma.exists_admissible
  have h := central_induced F E (dt k ψ hψ) ξ Γ
  have he : deltaFinite ξ (traceAddCharData F E (dt k ψ hψ)) Γ =
      (ξ.character b:ℂ) * deltaFinite ξ φ γ := by
    generalize traceAddCharData F E (dt k ψ hψ) = y at Γ hb ⊢
    subst y
    exact delta_additive_scale E ξ φ b γ Γ
  have hq := Full.residue_ne_zero F
  rw [ht,numerical,ha,induced_inertia_det F E hr ξ _ (atParameter_ord k) π hπ,
    h,he,residueCard_eq_of_residueDegree_eq_one F E hr,Nat.cast_add,add_div,
    Complex.cpow_add _ _ hq,pow_add]
  dsimp only [d]
  ring

end Induction

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (hl : ∀ χ : LocalQuasiCharData k⸨X⸩,
    lineD ψ χ = (-1 : ℂ)^(χ.conductor - 1 + 1) *
      numerical k⸨X⸩ (lineRep (lift k⸨X⸩ χ.character)) (dt k ψ hψ) (atParameter k))
  (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0)

local notation "E" => Extension T hT

/-- Signed numerical invariant of the induced line. -/
def expectedD (hd : LaurentSeries.derivative k T ≠ 0)
    (χ : LocalQuasiCharData k⸨X⸩) : ℂ :=
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  let R := induced k⸨X⸩ E ξ.character
  (-1 : ℂ)^(Module.finrank k⸨X⸩ E + swan k⸨X⸩ R) *
    numerical k⸨X⸩ R (dt k ψ hψ) (atParameter k)

theorem expectedD_ne_zero (χ : LocalQuasiCharData k⸨X⸩) : expectedD ψ hψ T hT hd χ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Invariants.numerical_ne_zero _ _ _)

include hl in
theorem expected_scalar :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : LocalQuasiCharData k⸨X⸩,
      expectedD ψ hψ T hT hd χ =
        c * (χ.character (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) * lineD ψ χ := by
  letI := (separable_iff T hT).mpr hd
  let b := Units.mk0 (LaurentSeries.derivative k T) hd
  let d := (unitOrder k⸨X⸩ b).toNat
  let c := (-1:ℂ)^d * (residueCard k⸨X⸩ : ℂ)^((d:ℂ)/2) *
    (CubicInductionConstant.langlandsConstant k⸨X⸩ E (dt k ψ hψ) : ℂ)
  have H (χ : LocalQuasiCharData k⸨X⸩) :
      expectedD ψ hψ T hT hd χ = c * (χ.character b : ℂ) * lineD ψ χ := by
    let ξ : LocalQuasiCharData (Extension T hT) := χ
    let vb : (Extension T hT)ˣ := b
    let π : (Extension T hT)ˣ := parameterUnit k
    let φ : LocalAddCharData (Extension T hT) := dt k ψ hψ
    let γ : AdmissibleGamma k⸨X⸩ χ (dt k ψ hψ) :=
      gammaDt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) χ
    have ht : traceAddCharData k⸨X⸩ E (dt k ψ hψ) = scaleAddCharData E φ vb :=
      trace_dt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) T hT hd
    rw [hl χ, numerical_line _ _ _ γ, atParameter_rec]
    exact induced_numerical_scalar k ψ hψ E (residue T hT) ξ φ rfl vb ht π (parameterUnit_ord k) γ
  refine ⟨c,?_,H⟩
  intro hc
  have h := H (trivialQuasiCharData k⸨X⸩)
  rw [hc,zero_mul,zero_mul] at h
  exact expectedD_ne_zero ψ hψ T hT hd _ h

omit [Finite k] in
private theorem ratio_value (χ η : ContinuousQuasiChar k⸨X⸩) (a : k⸨X⸩ˣ) :
    ((χ / η) a : ℂ) = (χ a : ℂ) / (η a : ℂ) := by
  change ((χ a / η a : ℂˣ) : ℂ) = _
  rw [Units.val_div_eq_div_val]

include hl in
/-- The common induction constant and different power cancel in the ratio. -/
theorem finite_extension_numerical (χ η : LocalQuasiCharData k⸨X⸩) :
    expectedD ψ hψ T hT hd χ / expectedD ψ hψ T hT hd η =
      ((χ.character / η.character) (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) *
        (lineD ψ χ / lineD ψ η) := by
  obtain ⟨c,hc,h⟩ := expected_scalar ψ hψ hl T hT hd
  rw [h χ,h η,mul_assoc,mul_assoc c,mul_div_mul_left _ _ hc,← div_mul_div_comm, ratio_value]

section Coordinate

variable (h1 : T.order = 1)

include hl h1 in
theorem expected_one (χ : LocalQuasiCharData k⸨X⸩) :
    expectedD ψ hψ T hT hd χ = lineD ψ (coordinate T hT χ) := by
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  let η := coordinate T hT χ
  have he : Module.finrank k⸨X⸩ E = 1 := by rw [degree,h1];rfl
  have hh := degree_one_swan k⸨X⸩ E he ξ.character
  change swan _ _ = swan k⸨X⸩ (lineRep (lift _ η.character)) at hh
  rw [line_swan k⸨X⸩ η] at hh
  rw [expectedD, degree_one_numerical _ _ he,
    hh, he, Nat.add_comm 1,hl]
  rfl

include hl h1 in
/-- Equation (unified-rank-one-coordinate). -/
theorem rank_one_coordinate (χ : LocalQuasiCharData k⸨X⸩) :
    lineD ψ (coordinate T hT χ) / lineD ψ χ =
      (χ.character (Units.mk0 (LaurentSeries.derivative k T)
        (uniformizer_derivative T hT h1)) : ℂ) := by
  have hd' := uniformizer_derivative T hT h1
  let ι := trivialQuasiCharData k⸨X⸩
  have hi : (coordinate T hT ι).conductor = 0 :=
    (canonicalLocalQuasiCharData k⸨X⸩ 1).isConductor.unique ι.isConductor
  have hι : lineD ψ (coordinate T hT ι) = lineD ψ ι := by
    rw [hl, hl, hi]
    rfl
  have h := finite_extension_numerical ψ hψ hl T hT hd' χ ι
  rw [expected_one ψ hψ hl T hT hd' h1, expected_one ψ hψ hl T hT hd' h1, hι,
    show ι.character = 1 from rfl, ratio_value,
    show ((1 : ContinuousQuasiChar k⸨X⸩)
      (Units.mk0 (LaurentSeries.derivative k T) hd') : ℂ) = 1 from rfl, div_one,
    ← mul_div_assoc] at h
  exact (div_eq_iff (lineD_ne_zero ψ χ)).mpr
    ((div_left_inj' (lineD_ne_zero ψ ι)).mp h)

end Coordinate

include hl in
/-- Induction compatibility for the difference of the two lines follows
from the Fourier ratio for this pair alone. -/
theorem induction_of_fourier_ratio (χ η : LocalQuasiCharData k⸨X⸩)
    (hratio : substitutionD ψ T hT hd χ / substitutionD ψ T hT hd η =
      ((χ.character / η.character) (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) *
        (lineD ψ χ / lineD ψ η)) :
    letI := (separable_iff T hT).mpr hd
    let ξ : LocalQuasiCharData (Extension T hT) := χ
    let ζ : LocalQuasiCharData (Extension T hT) := η
    Invariants.quotient ψ hψ (Multiplicative.ofAdd
      (virtualClass (Invariants.ind k E ξ.character) -
        virtualClass (Invariants.ind k E ζ.character))) = 1 := by
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  let ζ : LocalQuasiCharData (Extension T hT) := η
  let s (τ : LocalQuasiCharData (Extension T hT)) :=
    (-1 : ℂ)^(Module.finrank k⸨X⸩ E + swan k⸨X⸩ (induced k⸨X⸩ E τ.character))
  have h := hratio.trans (finite_extension_numerical ψ hψ hl T hT hd χ η).symm
  apply (Invariants.quotient_diff ψ hψ (Invariants.ind k E ξ.character)
    (Invariants.ind k E ζ.character)).mpr
  apply Units.ext
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val,
    Invariants.Phi_induced ψ hψ, Invariants.Phi_induced ψ hψ]
  change s ξ * substitutionD ψ T hT hd χ / (s ζ * substitutionD ψ T hT hd η) = _
  rw [← div_mul_div_comm, h, div_mul_div_comm, expectedD, expectedD]
  dsimp only [s]
  rw [sign_cancel, sign_cancel]
  rfl

end
end GL3LLC.Fourier.Stationary
