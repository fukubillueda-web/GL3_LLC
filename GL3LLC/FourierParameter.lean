import GL3LLC.LaumonTransform
import GL3LLC.FourierGaussian
import GL3LLC.LaurentAdaptedChange
import GL3LLC.RankThreeClasses

/-!
# The Fourier parameter for adapted cubic data

The tame field has coordinate b or its reciprocal according to the
sign of 3−m. Its induction is transformed from zero or infinity
and twisted by the inverse Gaussian line. The result is an actual
smooth complex Weil representation and defines a rank-three class.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction CubicResidueData GodementJacquet
open LaurentEmbedding.Extension WittPolar
noncomputable section

def source (m : ℕ) : Source := if m < 3 then .zero else .infinity

theorem source_range (m : ℕ) (hp : ¬3 ∣ m) :
    (source m).allowed (r m) m ∧ (source m).rank (r m) m = 3 := by
  unfold source Source.allowed r
  split
  · exact ⟨by simp,by simp only [Source.rank];omega⟩
  exact ⟨by intro;omega,by simp only [Source.rank];omega⟩

theorem standard_ne_one : standardPsi0 ≠ 1 := by
  intro h
  have he : ZMod.stdAddChar (1:ZMod 3) = 1 := DFunLike.congr_fun h _
  rw [← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at he
  exact one_ne_zero he

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (m : ℕ) (hp : ¬3 ∣ m) (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m)

/-- Induction from the field with the chosen tame monomial. -/
def input : FDRep ℂ (W k⸨X⸩) :=
  letI := tame_separable m c hp
  induced k⸨X⸩ (TameExtension m c hp) Γ

include hΓ in
theorem input_properties :
    let R := input m hp c Γ
    smooth k⸨X⸩ R ∧ Irreducible k⸨X⸩ R ∧ irreducibleOnInertia k⸨X⸩ R ∧
    Module.finrank ℂ R = r m ∧ swan k⸨X⸩ R = m := by
  letI := tame_separable m c hp
  have hm := Nat.pos_of_ne_zero (show m ≠ 0 by intro h; exact hp (by simp [h]))
  have ht : ¬ residueCharacteristic k⸨X⸩ ∣ Module.finrank k⸨X⸩ (TameExtension m c hp) := by
    rw [tame_degree,show residueCharacteristic k⸨X⸩ = 3 from ringChar.eq _ 3]
    exact r_prime_to_three m hp
  have hc : (canonicalLocalQuasiCharData k⸨X⸩ Γ).conductor = m+1 := by
    unfold sw at hΓ
    omega
  obtain ⟨hs,hd,hi,hj,_,hw⟩ := tame_induction k⸨X⸩ (TameExtension m c hp)
    (tame_residue m c hp) ht Γ m hm hc (by rw [tame_degree];exact r_coprime m hp)
  exact ⟨hs,hi,hj,hd.trans (tame_degree m c hp),hw⟩

/-- The local transform with the kernel ψ(b/t), before normalization. -/
def raw (hΓ : sw Γ = m) : FDRep ℂ (W k⸨X⸩) :=
  let h := input_properties m hp c Γ hΓ
  transform k standardPsi0 (source m) (input m hp c Γ) h.1 h.2.1

include hΓ in
theorem raw_properties :
    let R := raw m hp c Γ hΓ
    smooth k⸨X⸩ R ∧ Irreducible k⸨X⸩ R ∧ Module.finrank ℂ R = 3 ∧ swan k⸨X⸩ R = m := by
  obtain ⟨hs,hi,_,hd,hw⟩ := input_properties m hp c Γ hΓ
  obtain ⟨ha,hr⟩ := source_range m hp
  obtain ⟨hs',hi',hd',hw'⟩ := transform_simple k standardPsi0 standard_ne_one (source m)
    (input m hp c Γ) hs hi (by rwa [hd,hw])
  exact ⟨hs',hi',hd'.trans (by rwa [hd,hw]),hw'.trans hw⟩

/-- Equation (Fourier-construction). -/
def sigma (hΓ : sw Γ = m) : FDRep ℂ (W k⸨X⸩) :=
  twist (raw m hp c Γ hΓ) (Q k)⁻¹

include hΓ in
theorem basic_properties :
    let R := sigma m hp c Γ hΓ
    smooth k⸨X⸩ R ∧ Irreducible k⸨X⸩ R ∧ Module.finrank ℂ R = 3 ∧ swan k⸨X⸩ R = m ∧
      irreducibleOnWildInertia k⸨X⸩ R := by
  obtain ⟨hs,hi,hd,hw⟩ := raw_properties m hp c Γ hΓ
  have hu : unramified k⸨X⸩ (Q k)⁻¹ := fun g hg => by
    rw [MonoidHom.inv_apply,Q_unramified k g hg,inv_one]
  have hs' : smooth k⸨X⸩ (sigma m hp c Γ hΓ) := smooth_unramified_twist _ _ hs _ hu
  have hi' : Irreducible k⸨X⸩ (sigma m hp c Γ hΓ) := CubicWeil.irreducible_twist _ _ _ hi
  have hd' : Module.finrank ℂ (sigma m hp c Γ hΓ) = 3 := hd
  have hw' : swan k⸨X⸩ (sigma m hp c Γ hΓ) = m :=
    (swan_unramified _ _ hs (laurentPsi k) _ hu).trans hw
  refine ⟨hs',hi',hd',hw',irreducible_wild _ _ (laurentPsi k) hs' hi' ?_ 1 ?_⟩
  · rw [hd',hw']
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hp
  rw [hd',pow_one,show residueCharacteristic k⸨X⸩ = 3 from ringChar.eq _ 3]

/-- The parameter lies in the same space as the correspondence. -/
def parameter (hΓ : sw Γ = m) : RankThree.Weil k⸨X⸩ where
  rep := sigma m hp c Γ hΓ
  sm := (basic_properties m hp c Γ hΓ).1
  irr := (basic_properties m hp c Γ hΓ).2.1
  dim := (basic_properties m hp c Γ hΓ).2.2.1

theorem parameter_congr (hΓ : sw Γ = m) (Γ' : ContinuousQuasiChar k⸨X⸩)
    (hΓ' : sw Γ' = m) (he : Γ' = Γ) :
    parameter m hp c Γ' hΓ' = parameter m hp c Γ hΓ := by
  subst Γ'
  rfl

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (β : k⸨X⸩) (hprod : T*β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (htype : CubicAdapted T hT h3 m β ξ I χ)

include htype in
theorem adapted_input :
    sw (gamma m hp β (product_ne_zero T m c β hprod) ξ) = m := by
  have ht : ord k⸨X⸩ T = 3 := by
    rw [ord_laurent (LaurentEmbedding.parameter_ne_zero T hT),h3]
    rfl
  have hm := Nat.pos_of_ne_zero (show m ≠ 0 by intro h; exact hp (by simp [h]))
  have hb : ord k⸨X⸩ β = ↑(-(m:ℤ)) := by
    rw [show β = criticalB m c / T by
      rw [← hprod,mul_div_cancel_left₀ _ (LaurentEmbedding.parameter_ne_zero T hT)]]
    exact ord_initial m c T ht
  exact gamma_swan m hp β _ hb ξ
    ((unitRule_of_adapted T hT h3 m β ξ hm hb I χ htype).trivial hm ht hb)


include hprod htype in
/-- Applied form of the Fourier construction, with no separate conductor
or irreducibility hypotheses on the Fourier input. -/
theorem fourier_basic_properties :
    let Γ₀ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ h : sw Γ₀ = m,
      let R := parameter m hp c Γ₀ h
      R.rep = twist (raw m hp c Γ₀ h) (Q k)⁻¹ ∧
      swan k⸨X⸩ R.rep = m ∧ irreducibleOnWildInertia k⸨X⸩ R.rep ∧
      irreducibleOnInertia k⸨X⸩ (input m hp c Γ₀) := by
  intro Γ₀
  have hg := adapted_input m hp c T hT h3 β hprod ξ I χ htype
  have h := basic_properties m hp c Γ₀ hg
  exact ⟨hg,rfl,h.2.2.2.1,h.2.2.2.2,(input_properties m hp c Γ₀ hg).2.2.1⟩

include hprod htype in
/-- Critical normalization preserves the actual Fourier parameter
and the exact inducing character of the original representation. -/
theorem critical_parameter :
    let Γ₀ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (a : WittPolar.Vector k m) (η : ContinuousQuasiChar k⸨X⸩)
        (hn : critical a m ≠ 0) (hU : 0 < (criticalT a m c).order)
        (hu : (criticalT a m c).order = 3),
      let U := criticalT a m c
      let B := critical a m
      let Γ₁ := gamma m hp B hn η
      Standard a ∧ weight a = m ∧ Represents a Γ₀ ∧ U*B = criticalB m c ∧
      CubicAdapted U hU hu m B η I χ ∧ Γ₁ = Γ₀ ∧
      ∃ (hg : sw Γ₀ = m) (hg' : sw Γ₁ = m), parameter m hp c Γ₁ hg' = parameter m hp c Γ₀ hg := by
  intro Γ₀
  obtain ⟨a,η,hn,hU,hu,ha,hw,hr,_,_,_,_,hb,_,_,_,he,_,_,_,_,had,_⟩ :=
    critical_adapted T hT h3 m hp c β hprod ξ I χ htype
  have hg := adapted_input m hp c T hT h3 β hprod ξ I χ htype
  have hg' : sw (gamma m hp _ hn η) = m := by rwa [he]
  exact ⟨a,η,hn,hU,hu,ha,hw,hr,hb,had,he,hg,hg',parameter_congr m hp c Γ₀ hg _ hg' he⟩

end
end GL3LLC.Fourier
