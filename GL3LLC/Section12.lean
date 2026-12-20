import GL3LLC.Core
import Mathlib.Data.Int.GCD

/-!
# Section 12: the coprime-degree descent in equal characteristic

The deep Fourier comparison over the tame extensions is external mathematics.
The final descent from degrees 4 and 13, however, contains elementary but
decisive arithmetic: both transported small conductors enter the deep range,
and residual determinant/local-constant ambiguities are killed by coprime
power relations. Those steps are checked here.
-/

namespace GL3LLC

/-- For the exceptional conductors m=1,2, both degrees used in the paper
produce conductor greater than three and still prime to three. -/
theorem small_swan_transport_degrees {m : Nat} (hm : m = 1 ∨ m = 2) :
    3 < 4 * m ∧ ¬ 3 ∣ 4 * m ∧
    3 < 13 * m ∧ ¬ 3 ∣ 13 * m := by
  rcases hm with rfl | rfl <;> decide

/-- Generic coprime-power descent: an element killed by two coprime powers is
trivial. This is the algebraic core of both determinant and local-constant
descent in Theorem 12.7. -/
theorem coprime_power_descent
    {M : Type*} [Monoid M] {x : M} {a b : Nat}
    (hab : a.Coprime b) (ha : x ^ a = 1) (hb : x ^ b = 1) :
    x = 1 :=
  (pow_eq_one_iff_of_coprime hab).1 ⟨ha, hb⟩

/-- The determinant quotient is trivial once its fourth and thirteenth powers
are trivial. -/
theorem determinant_descent_four_thirteen
    {M : Type*} [Monoid M] {x : M}
    (h4 : x ^ 4 = 1) (h13 : x ^ 13 = 1) :
    x = 1 :=
  coprime_power_descent (by decide : Nat.Coprime 4 13) h4 h13

/-- Thirteenth power acts trivially on the ambiguity of order dividing four,
because 13 is congruent to 1 modulo 4. This formalizes the equality
g_F^13=g_F for the residual Gaussian factor in the degree-13 calculation. -/
theorem thirteenth_power_of_mu4
    {M : Type*} [Monoid M] {x : M} (h4 : x ^ 4 = 1) :
    x ^ 13 = x := by
  rw [show (13 : Nat) = 4 * 3 + 1 by decide, pow_add, pow_mul, h4]
  simp

/-- If the fourth power of a ratio is itself a fourth root of unity, then the
ratio has sixteenth power one. This is the exact step R^4 in mu_4 => R^16=1
in the degree-four argument of Theorem 12.7. -/
theorem fourth_power_mu4_gives_sixteenth
    {M : Type*} [Monoid M] {x : M}
    (h : (x ^ 4) ^ 4 = 1) :
    x ^ 16 = 1 := by
  rw [show (16 : Nat) = 4 * 4 by decide, pow_mul]
  exact h

/-- The two local-constant restrictions used in the paper,
R^13=1 and R^16=1, force R=1 because 13 and 16 are coprime. -/
theorem local_constant_descent_thirteen_sixteen
    {M : Type*} [Monoid M] {R : M}
    (h13 : R ^ 13 = 1) (h16 : R ^ 16 = 1) :
    R = 1 :=
  coprime_power_descent (by decide : Nat.Coprime 13 16) h13 h16

/-- Combined form matching the last two paragraphs of Theorem 12.7:
the degree-thirteen identity plus the degree-four mu_4 ambiguity already
imply the exact base-field local-constant identity. -/
theorem local_constant_descent_from_tame_degrees
    {M : Type*} [Monoid M] {R : M}
    (h13 : R ^ 13 = 1)
    (h4mu4 : (R ^ 4) ^ 4 = 1) :
    R = 1 := by
  apply local_constant_descent_thirteen_sixteen h13
  exact fourth_power_mu4_gives_sixteenth h4mu4

end GL3LLC
