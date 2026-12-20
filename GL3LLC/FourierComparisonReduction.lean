import GL3LLC.FourierTameGamma
import GL3LLC.FourierTameSquare
import GL3LLC.FourierTameDescent
import GL3LLC.FourierSecondSpecialization

/-!
# Arithmetic reduction of the Fourier comparison

For a large Swan parameter, normalization identifies the given model
with the origin of its deformation. For the two small parameters we
first normalize the source, then construct the two commuting squares,
their adapted lines and their matching parameters. The only comparison
of transforms required on the covers is the isomorphism on normalized
small inputs.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension TamePower CategoryTheory

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- The comparison needed at the origin of each large deformation. -/
def DeformationComparison (k : Type) [Field k] [Finite k] [CharP k 3] : Prop :=
  ∀ (D : Deformation k) (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ),
    D.adapted (Deformation.origin k) I χ → ∀ hs : IsSupercuspidal (rep I χ),
      D.initial.det = D.line (Deformation.origin k) ∧
        Match (laurentPsi k) (model I χ hs).cls D.initial.cls

/-- It suffices to construct the second determinant lines. -/
theorem deformation_comparison_of_second_line {B : Type*} [CommGroup B]
    [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] (e : ℂˣ →* B)
    (hi : Function.Injective e)
    (hs : ∀ (D : Deformation k) ν,
      WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y))) :
    DeformationComparison k :=
  fun D => D.match_of_second_line e hi (hs D)

/-- The geometric restriction assertion involves only the two normalized
small conductors and the two covers. Both substitutions and the conductor
of the restricted input are supplied to this assertion. -/
def SmallRestriction (k : Type) [Field k] [Finite k] [CharP k 3] : Prop :=
  ∀ (m : ℕ) (hp : ¬ 3 ∣ m), m = 1 ∨ m = 2 →
  ∀ (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m) (w : WittPolar.Vector k m),
    Standard w → weight w = m → Represents w Γ →
  ∀ (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]), a = 4 ∨ a = 13 →
  ∀ (U : k⸨X⸩) (hU : 0 < U.order) (V : k⸨X⸩) (c' : kˣ),
    U.order = ↑a → V.order = 3 → embed U hU (criticalT w m c) = V^a →
    V * embed U hU (critical w m) = criticalB (a*m) c' →
  ∀ hΓ' : sw (normLine U hU Γ) = a*m,
    letI := separable_of_modEq k a ha hmod
    Nonempty (LocalWeil.restrict k⸨X⸩ (FieldExt k a ha) (parameter m hp c Γ hΓ).rep ≅
      (parameter (a*m) (Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp)
        c' (normLine U hU Γ) hΓ').rep)

variable (hlarge : DeformationComparison k) (hsmall : SmallRestriction k)
  (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include hlarge ht in
/-- Large conductor comparison before critical normalization. -/
theorem large_comparison (hpos : 3 < m) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls := by
  obtain ⟨D,hΓ,_,hd,hs,hl,hp'⟩ :=
    exists_deformation T hT h3 m hpos hp c β hprod ξ I χ ht
  have h := hlarge D I χ hd hs
  rw [← D.fiber_zero, hl, hp'] at h
  exact ⟨hΓ, hs, h⟩

include hlarge hsmall in
/-- For a normalized small input we construct a square, transport the
adapted character and use the large comparison on the cover. -/
theorem upper_of_critical (hm : m = 1 ∨ m = 2) (w : WittPolar.Vector k m)
    (hw : Standard w) (hwt : weight w = m) (hn : critical w m ≠ 0)
    (hparam : 0 < (criticalT w m c).order) (hdeg : (criticalT w m c).order = 3)
    (had : CubicAdapted (criticalT w m c) hparam hdeg m (critical w m) ξ I χ)
    (hr : Represents w (gamma m hp (critical w m) hn ξ))
    (hΓ : sw (gamma m hp (critical w m) hn ξ) = m)
    (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) (hcover : a = 4 ∨ a = 13) :
    UpperMatch (criticalT w m c) hparam m (critical w m) ξ
      (parameter m hp c (gamma m hp (critical w m) hn ξ) hΓ) a ha hmod := by
  let Γ := gamma m hp (critical w m) hn ξ
  have hpa : ¬ 3 ∣ a := by unfold Nat.ModEq at hmod; omega
  have hp' := Nat.prime_three.not_dvd_mul hpa hp
  have hpos : 0 < m := by omega
  have hpos' : 3 < a*m := by rcases hcover with rfl | rfl <;> omega
  have hβ := ord_critical w m hw hwt.symm hpos hp
  obtain ⟨U,V,hU,hV,c',hu,hv,he,hsq,hprod'⟩ :=
    exists_square a ha hpa _ hparam hdeg m hp _ hβ
  obtain ⟨J,η,ht',hs,_⟩ := TamePower.adapted a ha hmod _ U V hparam hU hV hdeg hu hv hsq
    m hpos hp _ hβ ξ I χ had
  obtain ⟨hg',_,_,hmatch⟩ := large_comparison hlarge V hV hv (a*m) hp' c' _ hprod'
    (normLine U hU ξ) J η ht' hpos'
  have hγ := gamma_pull a hmod U hU hu m hp _ hn ξ
  have hΓ' : sw (normLine U hU Γ) = a*m := (congrArg sw hγ).symm.trans hg'
  have hi := hsmall m hp hm c Γ hΓ w hw hwt hr a ha hmod hcover
    U hU V c' hu hv he hprod' hΓ'
  rw [parameter_congr (a*m) hp' c' (normLine U hU Γ) hΓ' _ hg' hγ] at hmatch
  exact ⟨U,V,hU,hV,hu,hv,hsq,J,η,hs,_,ht',hi,hmatch⟩

include hlarge hsmall ht in
/-- The comparison on every monomial adapted model, including inseparable
cubic embeddings and both signs of the order of the source parameter. -/
theorem comparison_reduction :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls := by
  by_cases hpos : 3 < m
  · exact large_comparison hlarge T hT h3 m hp c β hprod ξ I χ ht hpos
  have hm : m = 1 ∨ m = 2 := by omega
  obtain ⟨w,η,hn,hU,hu,hw,hwt,hr,_,had,hγ,hΓ,hΓ',he⟩ :=
    critical_parameter m hp c T hT h3 β hprod ξ I χ ht
  have hβ := ord_critical w m hw hwt.symm (by omega) hp
  have hs : IsSupercuspidal (rep I χ) :=
    AutomorphicCubic.adapted_supercuspidal k⸨X⸩ (Extension _ hU) (cubic_degree _ hU hu)
      (Extension.residue _ hU) (uniformizer _ hU) (uniformizer_isUniformizer _ hU)
      m (by omega) hp (laurentPsi k) (laurentPsi_conductor k) (ringChar.eq _ 3)
      (identify _ hU (critical w m)) hβ η I χ had _ ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hr' : Represents w (gamma m hp (critical w m) hn η) := by rwa [hγ]
  have upper := upper_of_critical hlarge hsmall m hp c η I χ hm w hw hwt hn hU hu had hr' hΓ'
  have hwild := (basic_properties m hp c _ hΓ').2.2.2.2
  have h := tame_descent _ hU hu m (by omega) hp _ hβ η I χ had hs
    (parameter m hp c _ hΓ') hwild
    (upper 4 (by decide) (by decide) (Or.inl rfl))
    (upper 13 (by decide) (by decide) (Or.inr rfl))
  have hline := AutoClass.scalar_unique
    (model_scalar _ hU hu m _ η I χ had hs) (model_scalar T hT h3 m β ξ I χ ht hs)
  rw [he, hline] at h
  exact ⟨hΓ,hs,h⟩

include ht in
/-- Geometric form, with only the second determinant lines and the
restriction isomorphism as hypotheses. -/
theorem comparison_of_second_line {B : Type*} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] (e : ℂˣ →* B) (hi : Function.Injective e)
    (hs : ∀ (D : Deformation k) ν,
      WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (hr : SmallRestriction k) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hπ : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hπ).cls (parameter m hp c Γ hΓ).cls :=
  comparison_reduction (deformation_comparison_of_second_line e hi hs) hr
    T hT h3 m hp c β hprod ξ I χ ht

end
end GL3LLC.Fourier
