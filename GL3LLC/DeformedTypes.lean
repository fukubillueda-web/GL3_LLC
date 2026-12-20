import GL3LLC.DeformationCharacters
import GL3LLC.LaurentAdaptedChange

/-!
# Adapted types in the cubic deformation

The specialized Laurent parameter gives a totally ramified cubic
extension and an adapted inducing line at every point. On the principal
open, the different exponent is three and the quadratic formula holds
at floor half-depth. The specialization at zero retains the original
matrix subgroup and its inducing character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding.Extension

open Fourier WittPolar AutomorphicCubic GodementJacquet CompactInducedLine
open Section17Supercuspidal Section17ClassicalDepth

noncomputable section

variable {k K : Type} [Field k] [CharP k 3] [Field K] [Finite K] [CharP K 3] {n : ℕ}

/-- The deformed data define an adapted line even at exceptional points.
On the principal open the different and the Swan conductor are exact. -/
theorem deformed_type (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (f : k[X] →+* K) (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) :
    let B := WittLift.map f (deformedBeta a m e l)
    let T := WittLift.map f (deformedT a m e l c)
    let Γ := deformedGamma a e l f τ
    let ξ := deformedXi a m e l ha hm hpos hp f τ
    ∃ (hT : 0 < T.order) (h3 : T.order = 3),
      let p := (uniformizer T hT : Extension T hT)
      let β := identify T hT B
      Module.finrank K⸨X⸩ (Extension T hT) = 3 ∧
      ramificationIndex K⸨X⸩ (Extension T hT) = 3 ∧
      residueDegree K⸨X⸩ (Extension T hT) = 1 ∧
      ord (Extension T hT) β = ↑(-(m : ℤ)) ∧
      T * B = criticalB m (Units.map (f.comp Polynomial.C).toMonoidHom c) ∧
      gamma m hp B (deformedBeta_ne_zero a m e l ha hm hpos hp f) ξ = Γ ∧
      sw Γ = m ∧ sw ξ ≤ m - 1 ∧
      (∃ (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ),
        CubicAdapted T hT h3 m B ξ I χ ∧
        IsSupercuspidal (rep I χ) ∧ swanConductor K⸨X⸩ (rep I χ) = m) ∧
      (f (deformedL a m e l) ≠ 0 →
        Algebra.IsSeparable K⸨X⸩ (Extension T hT) ∧
        ord (Extension T hT) (Polynomial.aeval p (Polynomial.derivative (minpoly K⸨X⸩ p))) = 3 ∧
        sw ξ = m - 1 ∧
        ∀ x : Extension T hT, x ∈ lattice (Extension T hT) (↑(m/2 : ℕ)) →
          ∀ u : (Extension T hT)ˣ, (u : Extension T hT) = 1 + x →
            ξ u = (laurentPsi K).character
              (Algebra.trace K⸨X⸩ (Extension T hT)
                (β * (x - (x^2 : Extension T hT) / (2 : Extension T hT))))) := by
  intro B T Γ ξ
  obtain ⟨hB, ht, hmul, _, _, _, hgen⟩ :=
    deformed_specialization a m e l c ha hm hpos hp he hml hl f
  obtain ⟨_, _, hγ, hsw, hbound, hrule, hexact, hphase⟩ :=
    deformed_characters a m e l c ha hm hpos hp he hml hl f τ hτ
  have h3 : T.order = 3 := order_of_cubic_parameter T ht
  have hT : 0 < T.order := by omega
  have hext : ramificationIndex K⸨X⸩ (Extension T hT) = 3 := by
    rw [ramification, h3]
    rfl
  refine ⟨hT, h3, cubic_degree T hT h3, hext, residue T hT, hB, (mul_comm T B).trans hmul,
    hγ, hsw, hbound, adapted_of_unitRule T hT h3 m B ξ (by omega) hp hB hrule, ?_⟩
  intro hf
  have hd : ord K⸨X⸩ (LaurentSeries.derivative K T) = 3 := (hgen hf).1
  have hn : LaurentSeries.derivative K T ≠ 0 :=
    (ord_ne_top_iff _).mp (by rw [hd]; simp)
  refine ⟨(separable_iff T hT).mpr hn, (different_order T hT).trans hd, hexact hf, ?_⟩
  intro x hx u hu
  let z : K⸨X⸩ := x
  exact (hphase z hx u hu).trans (trace_phase T hT h3 (B * (z - z^2/2))).symm

variable [Finite k]

/-- For a normalized starting point both the character and the
adapted line specialize literally to the given ones. -/
theorem deformed_type_zero (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (hU : 0 < (criticalT a m c).order) (h3 : (criticalT a m c).order = 3)
    (Γ ξ : ContinuousQuasiChar k⸨X⸩)
    (hΓ : gamma m hp (critical a m) (critical_ne_zero a m ha hm (by omega) hp) ξ = Γ)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (htype : CubicAdapted (criticalT a m c) hU h3 m (critical a m) ξ I χ) :
    let f := Polynomial.evalRingHom (0 : k)
    let T := WittLift.map f (deformedT a m e l c)
    let B := WittLift.map f (deformedBeta a m e l)
    let τ := Γ / character a
    let η := deformedXi a m e l ha hm hpos hp f τ
    deformedGamma a e l f τ = Γ ∧ η = ξ ∧
    ∃ (hT : 0 < T.order) (h3' : T.order = 3), CubicAdapted T hT h3' m B η I χ := by
  obtain ⟨hγ, hη⟩ := deformed_characters_zero a m e l ha hm hpos hp Γ ξ hΓ
  refine ⟨hγ, hη, ?_⟩
  rw [hη, deformedBeta_zero, deformedT_zero a m e l c ha hm hpos hp]
  exact ⟨hU, h3, htype⟩

/-- Starting from any adapted line with monomial product, choose a
critical Witt representative and the deformation exponents. There is
a rational point in the principal open. At zero the corrected field
character still gives the original inducing line, hence the original
compact induction. -/
theorem deformation_of_adapted (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
    (m : ℕ) (hpos : 3 < m) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
    (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (htype : CubicAdapted T hT h3 m β ξ I χ) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (a : WittPolar.Vector k m) (ha : Standard a) (hm : m = weight a) (e l : ℕ),
      let f := Polynomial.evalRingHom (0 : k)
      let U := WittLift.map f (deformedT a m e l c)
      let B := WittLift.map f (deformedBeta a m e l)
      let τ := Γ / character a
      let η := deformedXi a m e l ha hm hpos hp f τ
      e ≤ m ∧ m - 1 = 3^e * l ∧ 0 < l ∧ ¬ 3 ∣ l ∧
      (∃ z : k, (z = 0 ∨ z = 1) ∧ (deformedL a m e l).eval z ≠ 0) ∧
      Represents a Γ ∧ QuasiCharTrivialOnUnitFiltration _ τ 1 ∧
      deformedGamma a e l f τ = Γ ∧ η = ξ * asChar k (B - β) ∧
      (∃ (hU : 0 < U.order) (h3' : U.order = 3), CubicAdapted U hU h3' m B η I χ) ∧
      IsSupercuspidal (rep I χ) ∧ swanConductor k⸨X⸩ (rep I χ) = m := by
  intro Γ
  obtain ⟨a, η, _, hU, h3', ha, hw, hr, _, _, _, hB, _, _, _, hη, hγ, _, _, _, _, ht, _⟩ :=
    critical_adapted T hT h3 m hp c β hprod ξ I χ htype
  obtain ⟨e, l, he, hml, hl, hlp⟩ := deformation_exponents m hpos
  obtain ⟨hΓ, hξ, hz⟩ :=
    deformed_type_zero a m e l c ha hw.symm hpos hp hU h3' Γ η hγ I χ ht
  refine ⟨a, ha, hw.symm, e, l, he, hml, hl, hlp,
    deformedL_open a m e l ha hw.symm hpos hp hlp, hr, hr.tame_quotient, hΓ,
    ?_, hz, ?_⟩
  · rw [hξ, hη, deformedBeta_zero]
  let U := criticalT a m c
  have hi : IsInduced I χ (rep I χ) := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  have hc : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  have hs := adapted_supercuspidal k⸨X⸩ (Extension U hU) (cubic_degree U hU h3')
    (residue U hU) (uniformizer U hU) (uniformizer_isUniformizer U hU) m (by omega) hp
    (laurentPsi k) (laurentPsi_conductor k) hc (identify U hU (critical a m)) hB η I χ ht _ hi
  exact ⟨hs, model_swan k⸨X⸩ (Extension U hU) (cubic_degree U hU h3')
    (residue U hU) (uniformizer U hU) (uniformizer_isUniformizer U hU)
    (laurentPsi k) (laurentPsi_conductor k) m (by omega) (identify U hU (critical a m))
    hB η I χ ht _ hi hs hc hp⟩

end
end GL3LLC.LaurentEmbedding.Extension
