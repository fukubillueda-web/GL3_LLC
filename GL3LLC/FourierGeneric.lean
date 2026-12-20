import GL3LLC.AbbesSaitoStationary
import GL3LLC.DeformedTypes

/-!
# Induction on the separable open of the cubic deformation

The differential is unchanged by the unramified modification making
the Witt character primitive. Thus the Legendre triple can be used
at its given Witt length. The two constant-line twists are undone
after the stationary-phase calculation.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction CategoryTheory WittPolar CubicResidueData
open LaurentEmbedding LaurentEmbedding.Extension

noncomputable section
variable {k : Type} [Field k] [CharP k 3] {n : ℕ}

section Triple

variable [Finite k]

theorem generic_induction (m : ℕ) (hm : 3 < m) (hp : ¬ 3 ∣ m) (c : kˣ)
    (T B : k⸨X⸩) (hr : Rational T) (hT : 0 < T.order)
    (ht : ord k⸨X⸩ T = 3) (hd : ord k⸨X⸩ (LaurentSeries.derivative k T) = 3)
    (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (hprod : B * T = criticalB m c)
    (A : WittPolar.Vector k n) (hn : 0 < n) (hf : Fil m A)
    (hD : D (A + last n B) = -B * LaurentSeries.derivative k T / T)
    (Γ ξ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m) (ha : Represents A Γ)
    (hbn : B ≠ 0) (hγ : gamma m hp B hbn ξ = Γ) :
    letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T
      (order_of_cubic_parameter _ hd))
    Nonempty (sigma m hp c Γ hΓ ≅ cubicSigma T hT ξ) := by
  have h3 := order_of_cubic_parameter _ ht
  have hd3 := order_of_cubic_parameter _ hd
  letI := (separable_iff T hT).mpr (derivative_ne_zero_of_order_three T hd3)
  letI := tame_separable m c hp
  let U := tameParameter m c
  have hU := tameParameter_pos m c hp
  have hu : U = (criticalB m c)⁻¹ := if_neg (by omega)
  have hrU : Rational U := hu.symm ▸ (rational_monomial m c).inv
  have hb : criticalB m c = U⁻¹ := by rw [hu,inv_inv]
  let R := input m hp c Γ
  obtain ⟨hs,hi,_,hdim,hsw⟩ := input_properties m hp c Γ hΓ
  let μ := normalize k R hs hi
  obtain ⟨hur,hsm,hfin⟩ := normalize_spec k R hs hi
  obtain ⟨ν,hν,hνu,hνf,hνi⟩ := finite_input m hp c Γ hΓ
  have hl : Module.finrank ℂ (twist R μ) < swan k⸨X⸩ (twist R μ) := by
    rw [finrank_twist,swan_unramified _ R hs (laurentPsi k) μ hur]
    change Module.finrank ℂ (input m hp c Γ) < swan k⸨X⸩ (input m hp c Γ)
    rw [hdim,hsw,r]
    omega
  obtain ⟨C,hcf,hcd,hcr,hci⟩ := exists_primitive A hf
  have htr : CyclicTrivialized k⸨X⸩ (character C) (3^(n+1)) :=
    cyclic_trivialization _ _ _ hci (by positivity)
  have hrep : Represents C (Γ * ν) := by
    apply (represents_iff _ _).mpr
    intro v hv
    rw [ContinuousMonoidHom.mul_apply,hνu _ (unitFiltration_le_unitGroup _ 1 hv),mul_one,
      (represents_iff _ _).mp ha v hv,(represents_iff _ _).mp hcr v hv]
  have heq : D (C + last n B) = -B * LaurentSeries.derivative k T / T := by
    rw [D_add_last,hcd,← D_add_last]
    exact hD
  obtain ⟨hne,ho,he,hνb,hνd,hb',hd'⟩ := legendre C m c T B hp ht hd hB hprod heq
  obtain ⟨_,hdc,_⟩ := legendre_nonzero m c T B hp ht hd hprod
  have hstat := abbes_saito U T hU hT hrU hr (criticalB m c) T⁻¹ hb rfl hb' hd' hdc
    (twist R μ) hsm (CubicWeil.irreducible_twist _ _ _ hi) hfin hl
    (Γ * ν) hνf hνi hn C hne (character_spec C) htr hrep m hcf ho he hνb hνd
    (by omega) (Q k) (Q_unramified k) (Q_geometric k)
  have he' := stationaryLine_eq T hT h3 hd3 m hp c B hbn hprod hdc ξ ν
  rw [hγ] at he'
  rw [he'] at hstat
  have h := undo_discriminant T hT ξ ν hνu _ hstat
  rw [hν] at h
  unfold sigma raw transform
  rw [show source m = .infinity from if_neg (by omega)]
  exact h

end Triple

variable {K : Type} [Field K] [Finite K] [CharP K 3]

/-- Equation (unified-generic-induction) for every specialization
in the principal open, including extensions of the constant field. -/
theorem deformed_induction (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (hn : 0 < n) (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (f : k[X] →+* K) (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) (hf : f (deformedL a m e l) ≠ 0) :
    let T := WittLift.map f (deformedT a m e l c)
    let Γ := deformedGamma a e l f τ
    let ξ := deformedXi a m e l ha hm hpos hp f τ
    let c' := Units.map (f.comp Polynomial.C).toMonoidHom c
    ∃ (hT : 0 < T.order) (hs : Algebra.IsSeparable K⸨X⸩ (Extension T hT)) (hΓ : sw Γ = m),
      letI := hs
      Nonempty (sigma m hp c' Γ hΓ ≅ cubicSigma T hT ξ) := by
  intro T Γ ξ c'
  obtain ⟨hB,ht,hprod,hfil,_,hD,hgen⟩ :=
    deformed_specialization a m e l c ha hm hpos hp he hml hl f
  obtain ⟨hrep,_,hγ,hΓ,_⟩ := deformed_characters a m e l c ha hm hpos hp he hml hl f τ hτ
  have hT : 0 < T.order := by rw [order_of_cubic_parameter _ ht];decide
  have hd := (hgen hf).1
  exact ⟨hT,(separable_iff T hT).mpr
    (derivative_ne_zero_of_order_three T (order_of_cubic_parameter _ hd)),hΓ,
    generic_induction m hpos hp c' T _ (rational_deformedT a m e l c ha hm hpos hp f)
      hT ht hd hB hprod _ hn hfil hD Γ ξ hΓ hrep _ hγ⟩

end
end GL3LLC.Fourier
