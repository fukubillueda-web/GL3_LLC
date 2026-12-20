import GL3LLC.FourierProfileReduction

/-!
# The two Fourier kernels on the common branch

All functions in this file use the source variable itself. The source
cover has equation vᵃ = b(y)/β(y). On the chart the chosen v equals
the target uniformizer times the branch through one. Both Fourier
phases reduce to the same quartic and constant, and the difference
of the two corrections is exactly the positive section.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section

namespace Curve
variable {F : Type} [Field F] {m n : ℕ}

def polar (m : ℕ) (A d u : F) := A / u^m + d / u
def critical (m : ℕ) (A d u : F) := -(A / u^m) + d / u
def monomial (m : ℕ) (c u : F) := c * u ^ (3-m)
def time (m : ℕ) (A d c u : F) := monomial m c u / critical m A d u
def lower (m : ℕ) (A d c t y : F) := polar m A d y + monomial m c y / t
def upper (m : ℕ) (A d y ρ : F) := polar m A d y + critical m A d y * ρ
def coboundary (x : F) := x^3 - x

theorem polar_change (m : ℕ) (A d u X : F) :
    polar m A d (u*(1+X)) = (A/u^m) / (1+X)^m + (d/u) / (1+X) := by
  rw [polar,mul_pow,div_div,div_div]

theorem critical_change (A d u X : F) (hm : (m = 1 ∧ d = 0) ∨ m = 2)
    (hb : critical m A d u ≠ 0) (hu : u ≠ 0) (hx : 1+X ≠ 0) :
    critical m A d (u*(1+X)) =
      critical m A d u * (1 + (d/u)/critical m A d u * X) / (1+X)^m := by
  rw [mul_add (critical m A d u), mul_one, ← mul_assoc, mul_div_cancel₀ _ hb]
  rcases hm with ⟨rfl,rfl⟩ | rfl
  · simp [critical,div_eq_mul_inv,mul_comm,mul_assoc]
  simp only [critical]
  field_simp
  ring

theorem monomial_change (m : ℕ) (c u X : F) :
    monomial m c (u*(1+X)) = monomial m c u * (1+X)^(3-m) := by
  rw [monomial,mul_pow,← mul_assoc]
  rfl

variable [CharP F 3]

theorem branch_eq (m n : ℕ) (hm : m ≤ 3) (X b c ρ : F)
    (hx : 1+X ≠ 0) (hv : 1+c*X ≠ 0)
    (hr : ρ^(3*n+1) = 1 + (X^3-c*X)/(1+c*X)) :
    (b * (1+c*X) / (1+X)^m) * ρ^(3*n+1) = b * (1+X)^(3-m) := by
  have he : (1+c*X) * ρ^(3*n+1) = (1+X)^3 := by
    rw [hr,mul_add,mul_one,mul_div_cancel₀ _ hv,add_pow_char,one_pow]
    ring
  rw [div_mul_eq_mul_div,mul_assoc,he]
  rw [show (1+X)^3 = (1+X)^(3-m) * (1+X)^m by rw [← _root_.pow_add,Nat.sub_add_cancel hm],
    ← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]

theorem kernels (A d c t u X ρ z : F) (hm : (m = 1 ∧ d = 0) ∨ m = 2)
    (hu : u ≠ 0) (ht : t ≠ 0) (hb : critical m A d u ≠ 0)
    (he : monomial m c u = t * critical m A d u)
    (hx : 1+X ≠ 0) (hv : 1 + (d/u)/critical m A d u * X ≠ 0)
    (hr : ρ^(3*n+1) = 1 + (X^3-(d/u)/critical m A d u * X) /
      (1 + (d/u)/critical m A d u * X))
    (hz : coboundary z = critical m A d u * (1 + (d/u)/critical m A d u * X) /
      (1+X)^m * (ρ^(3*n+1) - ρ)) :
    let y := u*(1+X)
    critical m A d y ≠ 0 ∧
    time m A d c y = t * ρ^(3*n+1) ∧
    lower m A d c t y = upper m A d y ρ + coboundary z := by
  let y := u*(1+X)
  have hc := critical_change A d u X hm hb hu hx
  have hn : critical m A d y ≠ 0 := by
    unfold y
    rw [hc]
    exact div_ne_zero (mul_ne_zero hb hv) (pow_ne_zero m hx)
  have heq : critical m A d y * ρ^(3*n+1) = critical m A d u * (1+X)^(3-m) := by
    unfold y
    rw [hc]
    exact branch_eq m n (by omega) X _ _ _ hx hv hr
  have htmp : monomial m c y = t * (critical m A d y * ρ^(3*n+1)) := by
    rw [heq,← mul_assoc,← he]
    exact monomial_change m c u X
  refine ⟨hn,?_,?_⟩
  · change time m A d c y = _
    rw [time,div_eq_iff hn,htmp]
    ring
  change lower m A d c t y = upper m A d y ρ + _
  rw [lower,upper,htmp,mul_div_cancel_left₀ _ ht,hz,← hc]
  unfold y
  ring

end Curve

end
end GL3LLC.Fourier.Quartic
