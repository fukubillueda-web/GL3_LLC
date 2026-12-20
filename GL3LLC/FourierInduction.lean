import GL3LLC.FourierLineDet
import GL3LLC.FourierInducedTwist
import GL3LLC.FourierInertiaInduction
import GL3LLC.LocalWeilEpsilon

/-!
# Induction compatibility of Fourier and epsilon invariants

An induction of a character admits a single finite-image twist, even
when reducible. We can therefore compute both Fourier invariants on
that actual representation. For residue degree one we also isolate
the common scalar involving the different and the induction constant.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction CubicInductionConstant ArtinTraceCharacter

noncomputable section
variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k⸨X⸩ E] [ValuativeExtension k⸨X⸩ E] [Module.Finite k⸨X⸩ E]
  [Algebra.IsSeparable k⸨X⸩ E] (χ : ContinuousQuasiChar E)

local notation "F" => k⸨X⸩

/-- Transform of an induced line, allowing arbitrary finite separable extensions. -/
def inducedFT : FDRep ℂ (W F) :=
  fromTwist k ψ (induced F E χ) (finite_twist_induced F E χ).choose

def inducedD : ℂ := (determinantCharacter (inducedFT k ψ E χ) (atParameter k) : ℂ)

def inducedPhi : ℂ :=
  (-1:ℂ) ^ (Module.finrank F E + swan F (induced F E χ)) * inducedD k ψ E χ

theorem inducedD_ne_zero : inducedD k ψ E χ ≠ 0 :=
  (determinantCharacter _ _).ne_zero

include hψ in
theorem induced_total :
    Module.finrank F E + swan F (induced F E χ) =
      artinConductor F (induced F E χ) + Module.finrank ℂ (inertiaFixed F (induced F E χ)) := by
  obtain ⟨μ,hu,hf⟩ := finite_twist_induced F E χ
  have h := total_rank k ψ hψ _ (smooth_induced F E χ) μ hu hf
  rw [← induced_finrank F E χ]
  exact h.1.symm.trans h.2

include hψ in
theorem induced_numerical :
    inducedPhi k ψ E χ = numerical F (induced F E χ) (dt k ψ hψ) (atParameter k) := by
  obtain ⟨hu,hf⟩ := (finite_twist_induced F E χ).choose_spec
  have h := fromTwist_numerical k ψ hψ _ (smooth_induced F E χ) _ hu hf _ (atParameter_rec k)
  rw [induced_finrank] at h
  exact h

include hψ in
theorem inducedD_eq :
    inducedD k ψ E χ = (-1:ℂ) ^ (Module.finrank F E + swan F (induced F E χ)) *
      numerical F (induced F E χ) (dt k ψ hψ) (atParameter k) := by
  rw [← induced_numerical,inducedPhi,sign_cancel]

include hψ in
/-- Equation (unified-induction-compatibility), in fact with equality
for each individual induced representation. -/
theorem induction_compatibility (η : ContinuousQuasiChar E) :
    inducedPhi k ψ E χ / inducedPhi k ψ E η =
      numerical F (induced F E χ) (dt k ψ hψ) (atParameter k) /
        numerical F (induced F E η) (dt k ψ hψ) (atParameter k) := by
  rw [induced_numerical k ψ hψ,induced_numerical k ψ hψ]

section Total

variable (hr : residueDegree k⸨X⸩ E = 1) (ξ : LocalQuasiCharData E)
  (φ : LocalAddCharData E) (hφ : φ.conductor = 0) (b : Eˣ)
  (hb : traceAddCharData k⸨X⸩ E (dt k ψ hψ) = scaleAddCharData E φ b)

local notation "R" => induced F E ξ.character

include hr hφ hb in
theorem induced_artin :
    (artinConductor F R : ℤ) = (ξ.conductor:ℤ) + unitOrder E b := by
  have h := artin_induced_of_residueDegree_one F E hr (dt k ψ hψ) ξ
  rwa [dt_conductor,mul_zero,add_zero,hb,scaleAddCharData_conductor,hφ,zero_add] at h

include hr hφ hb in
theorem different_nonneg : 0 ≤ unitOrder E b := by
  have h := induced_artin k ψ hψ E hr (trivialQuasiCharData E) φ hφ b hb
  rw [show (trivialQuasiCharData E).conductor = 0 from rfl,Nat.cast_zero,zero_add] at h
  omega

include hr hφ hb in
theorem induced_exponents :
    artinConductor F R = ξ.conductor + (unitOrder E b).toNat ∧
    Module.finrank F E + swan F R = ξ.conductor - 1 + 1 + (unitOrder E b).toNat := by
  have ha := induced_artin k ψ hψ E hr ξ φ hφ b hb
  have hn := different_nonneg k ψ hψ E hr φ hφ b hb
  rw [induced_total k ψ hψ,induced_inertia_finrank F E hr ξ]
  split <;> omega

include hr hφ hb in
theorem induced_scalar (π : Eˣ) (hπ : ord E (π:E) = 1)
    (γ : AdmissibleGamma E ξ φ) :
    let d := (unitOrder E b).toNat
    inducedD k ψ E ξ.character =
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
  rw [inducedD_eq k ψ hψ,ht,numerical,ha,induced_inertia_det F E hr ξ _ (atParameter_ord k) π hπ,
    h,he,residueCard_eq_of_residueDegree_eq_one F E hr,Nat.cast_add,add_div,
    Complex.cpow_add _ _ hq,pow_add]
  dsimp only [d]
  ring

end Total
end
end GL3LLC.Fourier
