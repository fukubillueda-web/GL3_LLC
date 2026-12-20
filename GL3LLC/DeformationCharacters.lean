import GL3LLC.DeformationSpecialization
import GL3LLC.WittUnitRule

/-!
# Multiplicative characters in the cubic deformation

A tame factor and the specialized Witt vector determine the source
character. Recovering the inducing character gives a uniform quadratic
phase on every fiber, including the origin. Its Swan conductor is exact
on the principal open where the derivative has order three.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open Fourier

noncomputable section

variable {k K : Type} [Field k] [Field K] {n : ℕ}

/-- The length used by `gamma_standard` accommodates the required
Verschiebung index for a term of weight `m - 1`. -/
theorem deformation_exponents (m : ℕ) (hpos : 3 < m) :
    ∃ e l : ℕ, e ≤ m ∧ m - 1 = 3^e * l ∧ 0 < l ∧ ¬ 3 ∣ l := by
  obtain ⟨e, l, hlp, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show m - 1 ≠ 0 by omega) 3 (by decide)
  have hl : 0 < l := Nat.pos_of_ne_zero fun h => hlp (h ▸ dvd_zero _)
  have := Nat.lt_pow_self (n := e) (show 1 < 3 by decide)
  have := Nat.le_mul_of_pos_right (3^e) hl
  exact ⟨e, l, by omega, heq, hl, hlp⟩

section Phase

variable [Finite k] [CharP k 3] {m : ℕ} {a : Vector k n}
  {t β : k⸨X⸩} {ξ : ContinuousQuasiChar k⸨X⸩}

/-- The logarithmic differential gives a quadratic phase starting at
floor half-depth, also for odd `m`. -/
theorem Represents.quadratic_rule (hr : Represents a ξ) (hf : Fil (m - 1) a)
    (hpos : 3 < m) (hd : D a = -β * LaurentSeries.derivative k t / t)
    (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (↑(m/2 : ℕ)))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    ξ u = (laurentPsi k).character (traceWeight t (β * (x - x^2/2))) := by
  rw [tame_unit_log a (m - 1) hf hf.exp_evaluation ξ hr (m/2) (by omega) x hx u hu, hd]
  unfold traceWeight
  congr 1
  ring

/-- The complementary character is tame by the defining property
of a Witt representative. -/
theorem Represents.tame_quotient (hr : Represents a ξ) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (ξ / character a) 1 := by
  rw [div_eq_mul_inv]
  exact hr

end Phase

variable (a : Vector k n) (m e l : ℕ) (c : kˣ)

/-- The tame complement times the specialized Witt character. -/
def deformedGamma [Finite K] [CharP K 3] (f : k[X] →+* K)
    (τ : ContinuousQuasiChar K⸨X⸩) : ContinuousQuasiChar K⸨X⸩ :=
  τ * character (mapW (n + 1) (WittLift.map f) (deformed a e l))

theorem deformedGamma_represents [Finite K] [CharP K 3] (f : k[X] →+* K)
    (τ : ContinuousQuasiChar K⸨X⸩) (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) :
    Represents (mapW (n + 1) (WittLift.map f) (deformed a e l)) (deformedGamma a e l f τ) := by
  apply (represents_iff _ _).mpr
  intro u hu
  rw [deformedGamma, ContinuousMonoidHom.mul_apply, hτ u hu, one_mul]

variable [CharP k 3] (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)

include ha hm hpos hp

theorem deformedBeta_ne_zero (f : k[X] →+* K) :
    WittLift.map f (deformedBeta a m e l) ≠ 0 :=
  ((deformedBeta_isUnit a m e l ha hm hpos hp).map (WittLift.map f)).ne_zero

/-- The character obtained by undoing the two Fourier factors. -/
def deformedXi [Finite K] [CharP K 3] (f : k[X] →+* K)
    (τ : ContinuousQuasiChar K⸨X⸩) : ContinuousQuasiChar K⸨X⸩ :=
  recover m hp _ (deformedBeta_ne_zero a m e l ha hm hpos hp f) (deformedGamma a e l f τ)

omit ha hm hpos hp in
/-- The tame complement is unchanged at the origin. -/
theorem deformedGamma_zero [Finite k] (Γ : ContinuousQuasiChar k⸨X⸩) :
    deformedGamma a e l (Polynomial.evalRingHom (0 : k)) (Γ / character a) = Γ := by
  rw [deformedGamma, deformed_zero, div_mul_cancel]

/-- Specializing both multiplicative characters at the origin recovers
the original source and inducing characters. -/
theorem deformed_characters_zero [Finite k] (Γ ξ : ContinuousQuasiChar k⸨X⸩)
    (hΓ : gamma m hp (critical a m) (critical_ne_zero a m ha hm (by omega) hp) ξ = Γ) :
    let f := Polynomial.evalRingHom (0 : k)
    let τ := Γ / character a
    deformedGamma a e l f τ = Γ ∧ deformedXi a m e l ha hm hpos hp f τ = ξ := by
  refine ⟨deformedGamma_zero a e l Γ, ?_⟩
  rw [deformedXi, deformedGamma_zero, ← hΓ]
  have hb := critical_ne_zero a m ha hm (by omega) hp
  have he := recover_change m hp (critical a m) hb ξ _
    (deformedBeta_ne_zero a m e l ha hm hpos hp (Polynomial.evalRingHom (0 : k))) 1
    (by rw [deformedBeta_zero, div_self hb]; simp)
  rw [he, deformedBeta_zero, sub_self, asChar_zero]
  exact mul_one ξ

/-- The phase and the conductor bound hold at every specialization.
On the nonvanishing locus the bound is attained. -/
theorem deformed_characters (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    [Finite K] [CharP K 3] (f : k[X] →+* K) (τ : ContinuousQuasiChar K⸨X⸩)
    (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) :
    let A := mapW (n + 1) (WittLift.map f) (deformed a e l)
    let B := WittLift.map f (deformedBeta a m e l)
    let T := WittLift.map f (deformedT a m e l c)
    let Γ := deformedGamma a e l f τ
    let ξ := deformedXi a m e l ha hm hpos hp f τ
    Represents A Γ ∧ Represents (A + last n B) ξ ∧
    gamma m hp B (deformedBeta_ne_zero a m e l ha hm hpos hp f) ξ = Γ ∧
    sw Γ = m ∧ sw ξ ≤ m - 1 ∧ UnitRule m T B ξ ∧
    (f (deformedL a m e l) ≠ 0 → sw ξ = m - 1) ∧
    ∀ x ∈ lattice K⸨X⸩ (↑(m/2 : ℕ)), ∀ u : K⸨X⸩ˣ, (u : K⸨X⸩) = 1 + x →
      ξ u = (laurentPsi K).character (traceWeight T (B * (x - x^2/2))) := by
  intro A B T Γ ξ
  have hb : B ≠ 0 := deformedBeta_ne_zero a m e l ha hm hpos hp f
  obtain ⟨hB, hT, _, _, hf, hd, hgen⟩ :=
    deformed_specialization a m e l c ha hm hpos hp he hml hl f
  have hr : Represents A Γ := deformedGamma_represents a e l f τ hτ
  have hξ : Represents (A + last n B) ξ := represents_recover m hp B hb A Γ hr
  have hγ : gamma m hp B hb ξ = Γ := gamma_recover m hp B hb Γ
  have hu : UnitRule m T B ξ := hξ.unitRule (hf.mono (by omega)) (by omega) hT hB hd
  refine ⟨hr, hξ, hγ, ?_, hξ.bound hf, hu, fun h => hξ.exact hf (by omega) (hgen h).2,
    hξ.quadratic_rule hf hpos hd⟩
  rw [← hγ]
  exact gamma_swan m hp B hb hB ξ (hu.trivial (by omega) hT hB)

end
end GL3LLC.WittPolar
