import GL3LLC.NearAdaptedTransfer
import GL3LLC.LaurentNearPhase
import GL3LLC.LaurentFieldRule
import GL3LLC.LaurentRamification
import GL3LLC.WittNormalization

/-!
# Adapted cubic data after a change of Laurent parameter

The exact correction to the field character is the Artin–Schreier
character of the difference of the two parameters. The resulting
model uses the very same matrix subgroup and inducing character.
In particular this applies to the critical Laurent parameter of a
standard Witt representative.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.LaurentEmbedding.Extension

open HahnSeries Fourier WittPolar AutomorphicCubic GodementJacquet
noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (T U : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order)
  (h3 : T.order = 3) (h3' : U.order = 3)

/-- Adapted data in the basis X², X, 1 of the cubic Laurent field. -/
abbrev CubicAdapted (m : ℕ) (β : k⸨X⸩) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) : Prop :=
  Adapted k⸨X⸩ (Extension T hT) (cubic_degree T hT h3) (residue T hT)
    (uniformizer T hT) (uniformizer_isUniformizer T hT)
    (laurentPsi k) m (identify T hT β) ξ I χ

omit [CharP k 3] in
private theorem ratio_val (x : k⸨X⸩ˣ) :
    ((embUnit k⸨X⸩ (Extension T hT) (cubic_degree T hT h3) (residue T hT)
      (uniformizer T hT) (uniformizer_isUniformizer T hT) x)⁻¹ *
      embUnit k⸨X⸩ (Extension U hU) (cubic_degree U hU h3') (residue U hU)
        (uniformizer U hU) (uniformizer_isUniformizer U hU) x).val =
    matrix T hT h3 ((x:k⸨X⸩)⁻¹) * matrix U hU h3' (x:k⸨X⸩) := by
  rw [Units.val_mul, ← map_inv, embUnit_val, embUnit_val]
  change matrix T hT h3 ((x⁻¹ : k⸨X⸩ˣ) : k⸨X⸩) * _ = _
  rw [Units.val_inv_eq_inv_val]
  rfl

/-- Change of cubic embedding at the exact half-depth threshold,
with no separability assumption on either parameter. -/
theorem adapted_change (m : ℕ) (hm : 0 < m) (β : k⸨X⸩)
    (hβ : ord k⸨X⸩ β = ↑(-(m:ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (hc : U/T-1 ∈ lattice k⸨X⸩ (↑(m/2:ℕ)+1))
    (htype : CubicAdapted T hT h3 m β ξ I χ) :
    CubicAdapted U hU h3' m (β*T/U) (ξ * asChar k (β*T/U - β)) I χ := by
  let a := (↑(m/2:ℕ) : ℤ)+1
  have ha : 0 < a := by omega
  have hnear : (a : WithTop ℤ) ≤ (U/T-1).orderTop := (lattice_iff _ _).mp hc
  have hn : β ≠ 0 := (ord_ne_top_iff _).mp (by rw [hβ]; simp)
  have ho : β.order = -(m:ℤ) := by rwa [ord_laurent hn, WithTop.coe_eq_coe] at hβ
  refine adapted_transfer k⸨X⸩ (Extension T hT) (Extension U hU)
    (cubic_degree T hT h3) (residue T hT) (uniformizer T hT) (uniformizer_isUniformizer T hT)
    (cubic_degree U hU h3') (residue U hU) (uniformizer U hU) (uniformizer_isUniformizer U hU)
    (laurentPsi k) (laurentPsi_conductor k) (ringChar.eq _ 3) m hm
    (identify T hT β) hβ (identify U hU (β*T/U)) ξ (ξ * asChar k (β*T/U - β))
    I χ htype (MulEquiv.refl k⸨X⸩ˣ) rfl ?_ ?_ ?_
  · intro x
    rw [IwahoriUnits.mem_U]
    erw [ratio_val T U hT hU h3 h3' x]
    let y : k⸨X⸩ˣ := x
    have h := matrix_ratio T U hT hU h3 h3' a ha hnear _ y.ne_zero
    rw [show a = ((m/2+1:ℕ):ℤ) by omega] at h
    exact h
  · have h := matrix_beta T U hT hU h3 h3' a ha hnear m β ho
    rw [show a - (m:ℤ) = 1 - (((m+1)/2:ℕ):ℤ) by omega] at h
    exact h
  intro x
  erw [ratio_val T U hT hU h3 h3' x]
  exact congrArg (ξ x * ·) (near_phase T U hT hU h3 h3' a ha hnear β (by omega) x).symm

omit [CharP k 3] [Finite k] in
theorem product_ne_zero (m : ℕ) (c : kˣ) (β : k⸨X⸩)
    (hprod : T * β = criticalB m c) : β ≠ 0 := by
  intro h
  apply criticalB_ne_zero m c
  rw [← hprod, h, mul_zero]

/-- The critical parameter preserves the adapted line, the monomial
and the full Fourier input character. The residual Witt differential
and the derivative of the actual minimal polynomial give the precise
conductor alternatives. -/
theorem critical_adapted (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
    (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (htype : CubicAdapted T hT h3 m β ξ I χ) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (a : WittPolar.Vector k m) (η : ContinuousQuasiChar k⸨X⸩)
      (hn : critical a m ≠ 0) (hU : 0 < (criticalT a m c).order)
      (h3' : (criticalT a m c).order = 3),
      let z := a + last m (critical a m)
      let U := criticalT a m c
      let B := critical a m
      let dt := LaurentSeries.derivative k U
      let p := (uniformizer U hU : Extension U hU)
      Standard a ∧ weight a = m ∧ Represents a Γ ∧
      embed U hU (single 1 1) = U ∧ (∀ x, (embed U hU x).order = 3*x.order) ∧
      ord k⸨X⸩ U = 3 ∧ ord k⸨X⸩ B = ↑(-(m:ℤ)) ∧ U*B = criticalB m c ∧
      U/T-1 ∈ lattice k⸨X⸩ (↑(m/2:ℕ)+1) ∧
      (∃ y : unitFiltration k⸨X⸩ 1, (y.val : k⸨X⸩)^2 = B/β) ∧
      η = ξ * asChar k (B-β) ∧ gamma m hp B hn η = Γ ∧
      Fil (m-1) z ∧ Represents z η ∧ D z = -B*dt/U ∧ UnitRule m U B η ∧
      CubicAdapted U hU h3' m B η I χ ∧
      ((IsPurelyInseparable k⸨X⸩ (Extension U hU) ∧ dt = 0 ∧
        QuasiCharTrivialOnUnitFiltration _ η 1) ∨
        (Algebra.IsSeparable k⸨X⸩ (Extension U hU) ∧
          ∃ w : ℕ, 1 ≤ w ∧ w ≤ m-1 ∧ ord k⸨X⸩ dt = ↑((w:ℤ)+2) ∧
            ord (Extension U hU) (Polynomial.aeval p
              (Polynomial.derivative (minpoly k⸨X⸩ p))) = ↑((w:ℤ)+2) ∧
            sw η = m-w)) := by
  have ht : ord k⸨X⸩ T = 3 := by
    rw [ord_laurent (parameter_ne_zero T hT), h3]
    rfl
  have hb : β = criticalB m c / T := by
    rw [← hprod, mul_div_cancel_left₀ _ (parameter_ne_zero T hT)]
  subst β
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => hp (by rw [he]; simp))
  have ho := ord_initial m c T ht
  have hr := unitRule_of_adapted T hT h3 m _ ξ hm ho I χ htype
  obtain ⟨a, _, η, hn, ha, hw, hΓ, _, _, hu, hB, hmul, hc, hy, hη, hg,
    hfil, hrep, hd, hunit, hcases⟩ := critical_normalization m hp c T ht ξ hr
  let U := criticalT a m c
  have hu3 : U.order = 3 := order_of_cubic_parameter U hu
  have hup : 0 < U.order := by omega
  refine ⟨a, η, hn, hup, hu3, ha, hw, hΓ, embed_X U hup,
    fun x => (embed_order U hup x).trans (by rw [hu3]),
    hu, hB, hmul, hc, hy, hη, hg, hfil, hrep, hd, hunit, ?_, ?_⟩
  · have he : criticalB m c / T * T / U = critical a m := by
      rw [div_mul_cancel₀ _ (parameter_ne_zero T hT), div_eq_iff (parameter_ne_zero U hup),
        mul_comm]
      exact hmul.symm
    have hnew := adapted_change T U hT hup h3 hu3 m hm _ ho ξ I χ hc htype
    rwa [he, ← hη] at hnew
  rcases hcases with ⟨hz, htriv⟩ | ⟨w, hw1, hwm, hord, hsw⟩
  · exact Or.inl ⟨purelyInseparable_of_derivative_zero U hup hu3 hz, hz, htriv⟩
  have hne : LaurentSeries.derivative k U ≠ 0 :=
    (ord_ne_top_iff _).mp (by rw [hord]; simp)
  exact Or.inr ⟨(separable_iff U hup).mpr hne, w, hw1, hwm, hord,
    (different_order U hup).trans hord, hsw⟩

end
end GL3LLC.LaurentEmbedding.Extension
