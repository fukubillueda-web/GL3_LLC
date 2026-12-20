import GL3LLC.FourierFullComponent
import GL3LLC.FourierProfileFrame
import GL3LLC.FourierComparisonReduction

/-!
# Tame compatibility at the two initial conductors

Use the same finite chart for the restricted and norm-pulled
parameters. Both raw transforms have rank three independently of
the component argument. The chosen upper sheet is stable and its
translation on the normalized cover agrees with the lower one.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier
open LocalWeil WittPolar LaurentEmbedding TamePower Quartic Component CategoryTheory
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra k⸨X⸩ L]
  [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

namespace Quartic.OnSource

variable {m a : ℕ} {P : Profile k m} {c : kˣ} {u : L} {D : ChartData L}
  (h : OnSource P a c L u D)

omit [Finite k] [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L] in
theorem clean [CharP (ResidueField L) 3] : h.frame.reduction.Clean 3 := by
  unfold Frame.reduction
  rw [h.frame_residual]
  exact quartic_component _

variable (i : L →ₐ[k⸨X⸩] Ω k) (τ : ContinuousQuasiChar k⸨X⸩)
  {R U : FDRep ℂ (W k⸨X⸩)} (hR : (P.down a c).presents τ R)
  (hr : Module.finrank ℂ R = 3)

include hR hr in
theorem component_iso [CharP (ResidueField L) 3] :
    Function.Bijective (inject (P.down a c) τ h.frame i (lowerSheet D)) ∧
    Function.Bijective (read (P.down a c) τ h.frame i (lowerSheet D)) :=
  full_component _ _ _ _ _ h.frame_good h.down_fits hR hr h.clean

include hR hr in
theorem invariant [CharP (ResidueField L) 3] (g : W k⸨X⸩) : h.frame.Stable i g :=
  stable_component _ _ _ _ _ h.frame_good h.down_fits hR hr h.clean (by decide) g

include h i hR hr in
theorem compare (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])
    (hU : (P.up a c).presents τ U) (hu : Module.finrank ℂ U = 3) : Nonempty (R ≅ U) := by
  haveI : CharP (ResidueField L) 3 := by
    have he : ringChar (ResidueField L) = 3 :=
      (residueCharacteristic_extension_eq k⸨X⸩ L).trans (ringChar.eq _ 3)
    rw [← he]
    exact ringChar.charP _
  exact Component.comparison _ τ h.frame i _ h.frame_good h.down_fits hR hr h.clean
    (by decide) _ _ (h.up_fits ha) hU hu
      (fun g hg => ⟨h.down_preserves i g hg,h.up_preserves i hmod g hg,
        h.shift_eq i hmod g hg⟩)

end Quartic.OnSource

/-- Tame extension on the normalized sources, with the inverse
Gaussian twist restored. The degree need only be 1 modulo 3. -/
theorem tame_compatibility (m : ℕ) (hp : ¬ 3 ∣ m) (hm : m = 1 ∨ m = 2)
    (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m) (w : WittPolar.Vector k m)
    (hw : Standard w) (he : weight w = m) (hr : Represents w Γ)
    (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])
    (U : k⸨X⸩) (hU : 0 < U.order) (V : k⸨X⸩) (c' : kˣ)
    (hu : U.order = ↑a) (hv : V.order = 3) (ht : embed U hU (criticalT w m c) = V^a)
    (hb : V * embed U hU (critical w m) = criticalB (a*m) c')
    (hΓ' : sw (normLine U hU Γ) = a*m) :
    letI := separable_of_modEq k a ha hmod
    Nonempty (restrict k⸨X⸩ (FieldExt k a ha) (parameter m hp c Γ hΓ).rep ≅
      (parameter (a*m) (Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp)
        c' (normLine U hU Γ) hΓ').rep) := by
  letI := separable_of_modEq k a ha hmod
  obtain ⟨P,τ,_,hc,hτ,hq⟩ := Profile.of_parameter w hw he hm Γ hr
  rw [criticalT,hc] at ht
  rw [hc] at hb
  obtain ⟨L,_,_,_,_,_,_,_,_,u,D,h⟩ := P.finite_chart a ha hmod c U hU hu V hv ht
  let i : L →ₐ[k⸨X⸩] Ω k := IsAlgClosed.lift
  have hp' := Nat.prime_three.not_dvd_mul (show ¬3 ∣ a by unfold Nat.ModEq at hmod; omega) hp
  have h₁ := P.down_presents a c ha hmod hp τ hτ Γ hq hΓ
  have h₂ := P.up_presents a c ha hmod hp τ hτ Γ hq U hU V c' hu hv ht hb hΓ'
  exact normalize_iso k a ha hmod (raw m hp c Γ hΓ)
    (raw (a*m) hp' c' (normLine U hU Γ) hΓ')
    (h.compare i τ h₁ (raw_properties m hp c Γ hΓ).2.2.1 ha hmod h₂
      (raw_properties (a*m) hp' c' _ hΓ').2.2.1)

theorem small_restriction : SmallRestriction k :=
  fun m hp hm c Γ hΓ w hw he hr a ha hmod _ =>
    tame_compatibility m hp hm c Γ hΓ w hw he hr a ha hmod

end
end GL3LLC.Fourier
