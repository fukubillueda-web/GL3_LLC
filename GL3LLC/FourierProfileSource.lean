import GL3LLC.FourierLocalSource

/-!
# Rational presentations of the two small Fourier sources

The lower source uses the trivial cover and the power change of the
target parameter. On the upper source we instead extract the tame root
of the source time. Both use the same polar character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial

namespace GL3LLC.Fourier.Quartic.Profile

open Component LocalWeil WittPolar LaurentEmbedding TamePower

noncomputable section

variable {k : Type} [Field k] {m : ℕ} (P : Profile k m)

open Polynomial in
def polarFormula : Formula k :=
  ⟨C (P.A : k) * X + C P.d * X ^ m, X ^ m * X⟩

open Polynomial in
def criticalFormula : Formula k :=
  ⟨-C (P.A : k) * X + C P.d * X ^ m, X ^ m * X⟩

open Polynomial in
def timeFormula (c : kˣ) : Formula k :=
  ⟨C (c : k) * X ^ (3 - m) * P.criticalFormula.den, P.criticalFormula.num⟩

variable (a : ℕ) (c : kˣ)

open Polynomial in
def down : Cover k where
  n := 1
  T := ⟨1, 1⟩
  B := ⟨C (c : k) * X ^ (3 - m), 1⟩
  f := P.polarFormula
  level := a

def up : Cover k where
  n := a
  T := P.timeFormula c
  B := P.criticalFormula
  f := P.polarFormula
  level := 1

section Evaluation

variable {E : Type} [Field E] (i : k →+* E)

private theorem eval_polar (y : E) (hy : y ≠ 0) :
    P.polarFormula.regular i y ∧
      P.polarFormula.value i y = Curve.polar m (i P.A) (i P.d) y := by
  simp only [Formula.regular, Formula.value, polarFormula, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Curve.polar]
  exact ⟨mul_ne_zero (pow_ne_zero _ hy) hy, by field_simp⟩

private theorem eval_critical (y : E) (hy : y ≠ 0) :
    P.criticalFormula.regular i y ∧
      P.criticalFormula.value i y = Curve.critical m (i P.A) (i P.d) y := by
  simp only [Formula.regular, Formula.value, criticalFormula, Polynomial.eval₂_mul,
    Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_neg, Curve.critical]
  exact ⟨mul_ne_zero (pow_ne_zero _ hy) hy, by field_simp⟩

private theorem eval_time (y : E) (hy : y ≠ 0)
    (hcrit : Curve.critical m (i P.A) (i P.d) y ≠ 0) :
    (P.timeFormula c).regular i y ∧
      (P.timeFormula c).value i y = Curve.time m (i P.A) (i P.d) (i c) y := by
  have h := (P.eval_critical i y hy).2
  rw [← h, Formula.value] at hcrit
  refine ⟨fun h0 => hcrit (by rw [show P.criticalFormula.num.eval₂ i y = 0 from h0, zero_div]), ?_⟩
  rw [Curve.time, ← h, Formula.value, Formula.value, div_div_eq_mul_div]
  simp only [timeFormula, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Curve.monomial]

private theorem eval_down_B (y : E) :
    (P.down a c).B.value i y = Curve.monomial m (i c) y := by
  simp [down, Formula.value, Curve.monomial]

theorem down_phase (π y : E) (hy : y ≠ 0) :
    (P.down a c).regular i y 1 ∧
      (P.down a c).phase i π y 1 = Curve.lower m (i P.A) (i P.d) (i c) (π ^ a) y := by
  obtain ⟨hf, he⟩ := P.eval_polar i y hy
  refine ⟨⟨hy, by simp [down, Formula.regular], by simp [down, Formula.regular],
    hf, one_ne_zero, by simp [down, Formula.value], ?_⟩, ?_⟩
  · rw [P.eval_down_B a c i, Curve.monomial]
    exact mul_ne_zero ((map_ne_zero i).mpr c.ne_zero) (pow_ne_zero _ hy)
  rw [Cover.phase, P.eval_down_B a c i, one_mul]
  exact congrArg (· + Curve.monomial m (i c) y / π ^ a) he

theorem up_phase (ha : 0 < a) (i : k →+* E) (π y ρ : E) (hπ : π ≠ 0) (hy : y ≠ 0)
    (hcrit : Curve.critical m (i P.A) (i P.d) y ≠ 0)
    (ht : Curve.time m (i P.A) (i P.d) (i c) y = π ^ a * ρ ^ a) :
    (P.up a c).regular i y (π * ρ) ∧
      (P.up a c).phase i π y (π * ρ) = Curve.upper m (i P.A) (i P.d) y ρ := by
  have hn : Curve.time m (i P.A) (i P.d) (i c) y ≠ 0 :=
    div_ne_zero (mul_ne_zero ((map_ne_zero i).mpr c.ne_zero) (pow_ne_zero _ hy)) hcrit
  obtain ⟨hf, he⟩ := P.eval_polar i y hy
  obtain ⟨hB, hb⟩ := P.eval_critical i y hy
  obtain ⟨hT, htime⟩ := P.eval_time c i y hy hcrit
  have hv : π * ρ ≠ 0 := by
    rw [ht, ← mul_pow] at hn
    exact fun h0 => hn (by rw [h0, zero_pow ha.ne'])
  refine ⟨⟨hy, hT, hB, hf, hv, (mul_pow _ _ _).trans (ht.symm.trans htime.symm),
    hb.symm ▸ hcrit⟩, ?_⟩
  rw [Cover.phase, up, Curve.upper]
  dsimp only
  rw [he, hb, pow_one, mul_assoc, mul_div_cancel_left₀ _ hπ, mul_comm ρ]

end Evaluation

private theorem single_power (j : ℤ) (z : k) :
    HahnSeries.C z * (parameterUnit k : k⸨X⸩) ^ j = HahnSeries.single j z := by
  rw [parameterUnit_val, ← RatFunc.single_zpow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

private theorem leading_origin :
    HahnSeries.C (P.A : k) / (parameterUnit k : k⸨X⸩) ^ m = P.leading := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  exact single_power _ _

private theorem lower_origin :
    HahnSeries.C P.d / (parameterUnit k : k⸨X⸩) = P.lower := by
  rw [div_eq_mul_inv, ← zpow_neg_one]
  exact single_power _ _

theorem polar_origin : P.polarFormula.origin = P.wild := by
  rw [Formula.origin, (P.eval_polar _ _ (parameterUnit k).ne_zero).2, Curve.polar,
    P.leading_origin, P.lower_origin]
  rfl

theorem critical_origin : P.criticalFormula.origin = P.beta := by
  rw [Formula.origin, (P.eval_critical _ _ (parameterUnit k).ne_zero).2, Curve.critical,
    P.leading_origin, P.lower_origin]
  rfl

theorem down_B_origin : (P.down a c).B.origin = criticalB m c := by
  rw [Formula.origin, P.eval_down_B, Curve.monomial, ← zpow_natCast, Nat.cast_sub P.small.le]
  exact single_power _ _

variable [Finite k]

theorem time_origin :
    (P.timeFormula c).defined ∧ (P.timeFormula c).origin = P.time c := by
  have h := (P.eval_critical HahnSeries.C _ (parameterUnit k).ne_zero).2
  have hb := P.critical_origin
  rw [Formula.origin, h] at hb
  obtain ⟨ht, he⟩ := P.eval_time c HahnSeries.C _ (parameterUnit k).ne_zero
    (by rw [hb]; exact P.beta_ne)
  refine ⟨ht, he.trans ?_⟩
  rw [Curve.time, hb, time, ← P.down_B_origin 1 c, Formula.origin, P.eval_down_B]

variable (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])

omit [Finite k] in
theorem down_defined (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) : (P.down a c).defined := by
  have hn : ¬3 ∣ a := by unfold Nat.ModEq at hmod; omega
  exact ⟨Nat.one_pos, show ¬ 3 ∣ 1 by decide, ha, hn, by simp [down, Formula.defined, Formula.regular],
    by simp [down, Formula.defined, Formula.regular],
    (P.eval_polar _ _ (parameterUnit k).ne_zero).1,
    by simp [down, Formula.origin, Formula.value]⟩

theorem up_defined (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) : (P.up a c).defined := by
  have hn : ¬3 ∣ a := by unfold Nat.ModEq at hmod; omega
  refine ⟨ha, hn, Nat.one_pos, show ¬ 3 ∣ 1 by decide, (P.time_origin c).1,
    (P.eval_critical _ _ (parameterUnit k).ne_zero).1,
    (P.eval_polar _ _ (parameterUnit k).ne_zero).1, ?_⟩
  change (P.timeFormula c).origin ≠ 0
  rw [(P.time_origin c).2, time]
  exact div_ne_zero (criticalB_ne_zero _ _) P.beta_ne

variable [CharP k 3] (hp : ¬ 3 ∣ m) (τ : ContinuousQuasiChar k⸨X⸩)
  (hτ : QuasiCharTrivialOnUnitFiltration _ τ 1) (Γ : ContinuousQuasiChar k⸨X⸩)
  (hΓeq : Γ = τ * asChar k P.wild)

include hτ hΓeq

theorem down_presents (hΓ : sw Γ = m) :
    letI := separable_of_modEq k a ha hmod
    (P.down a c).presents τ (restrict k⸨X⸩ (FieldExt k a ha) (raw m hp c Γ hΓ)) := by
  letI := separable_of_modEq k a ha hmod
  refine ⟨P.down_defined a c ha hmod, hτ, m, hp, c, Or.inl ⟨rfl,
    by simp [down, Formula.origin, Formula.value], P.down_B_origin a c, a, rfl, ha, hmod, ?_⟩⟩
  have he : (P.down a c).line τ = Γ := by
    change τ * asChar k P.polarFormula.origin = _
    rw [P.polar_origin, hΓeq]
  rw [he]
  exact ⟨hΓ, rfl⟩

include ha in
theorem up_presents (U : k⸨X⸩) (hU : 0 < U.order) (V : k⸨X⸩) (c' : kˣ)
    (hu : U.order = ↑a) (hv : V.order = 3) (ht : embed U hU (P.time c) = V ^ a)
    (hb : V * embed U hU P.beta = criticalB (a * m) c')
    (hΓ' : sw (normLine U hU Γ) = a * m) :
    (P.up a c).presents τ (raw (a * m)
      (Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp)
      c' (normLine U hU Γ) hΓ') := by
  have hn : ¬3 ∣ a := by unfold Nat.ModEq at hmod; omega
  have ht' : embed U hU (P.up a c).T.origin = V ^ a := by
    change embed U hU (P.timeFormula c).origin = _
    rw [(P.time_origin c).2, ht]
  refine ⟨P.up_defined a c ha hmod, hτ, a * m, Nat.prime_three.not_dvd_mul hn hp, c',
    Or.inr ⟨rfl, U, hU, V, hu, ht', source_minpoly a hn U hU hu V hv _ ht',
      source_generator a hn U hU hu V hv, ?_, ?_⟩⟩
  · change V * embed U hU P.criticalFormula.origin = _
    rw [P.critical_origin, hb]
  have he : (P.up a c).line τ = Γ := by
    change τ * asChar k P.polarFormula.origin = _
    rw [P.polar_origin, hΓeq]
  rw [he]
  exact ⟨hΓ', rfl⟩

end
end GL3LLC.Fourier.Quartic.Profile
