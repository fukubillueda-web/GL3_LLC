import GL3LLC.Core
import Lean.Elab.Tactic.Omega

/-!
# Sections 8 and 11: deep-range conductor inequalities and epsilon propagation

The deep separable comparison repeatedly uses a small package of integer
inequalities before the stationary formula can be invoked. These are proved
here directly. The geometric specialization/Chebotarev input of Section 11
is not reproduced here; only the logical propagation after that input is.
-/

namespace GL3LLC

/-- The low-twist depth estimate in the proof of Theorem 8.4. -/
theorem deep_low_nstar_gt_twice_twist
    {m w d : Nat} (hdeep : 3 * w < m) (hlow : 3 * d < m) :
    2 * d < m - w := by
  omega

/-- In the high-twist range of Theorem 8.4 one necessarily has d>w, and
therefore 3d-w>2d. -/
theorem deep_high_nstar_gt_twice_twist
    {m w d : Nat} (hdeep : 3 * w < m) (hhigh : m < 3 * d) :
    w < d ∧ 2 * d < 3 * d - w := by
  omega

/-- If n_*>2d, then the stationary depth
j=floor((n_*+1)/2) is strictly larger than d. -/
theorem stationary_half_depth_gt_twist {n d : Nat} (h : 2 * d < n) :
    d < (n + 1) / 2 := by
  omega

/-- In the high-twist range the stationary depth also dominates the adapted
quadratic depth required by Theorem 8.4. -/
theorem deep_high_stationary_depth_dominates
    {m w d : Nat} (hdeep : 3 * w < m) (hhigh : m < 3 * d) :
    (m + 1 - w) / 2 ≤ (3 * d - w + 1) / 2 := by
  omega

/-- In the low-twist range the two ways of writing the adapted depth coincide. -/
theorem deep_low_stationary_depth_rewrite
    {m w : Nat} (hdeep : 3 * w < m) :
    (m - w + 1) / 2 = (m + 1 - w) / 2 := by
  omega

/-- Unified arithmetic package for Theorem 8.4.
For S=max(m,3d), n_*=S-w, and j=floor((n_*+1)/2), the hypotheses
m>3w and 3 does not divide m force n_*>2d, j>d, and make j at least
the quadratic adaptedness depth. The nondivisibility assumption is used
exactly to exclude m=3d. -/
theorem deep_separable_stationary_depth
    {m w d : Nat}
    (hdeep : 3 * w < m)
    (hprime : ¬ 3 ∣ m) :
    let S := max m (3 * d)
    let nstar := S - w
    let j := (nstar + 1) / 2
    2 * d < nstar ∧ d < j ∧ (m + 1 - w) / 2 ≤ j := by
  dsimp
  have hneq : m ≠ 3 * d := by
    intro heq
    apply hprime
    use d
  by_cases hlow : 3 * d < m
  · have hmax : max m (3 * d) = m :=
      Nat.max_eq_left (Nat.le_of_lt hlow)
    rw [hmax]
    omega
  · have hhigh : m < 3 * d := by omega
    have hmax : max m (3 * d) = 3 * d :=
      Nat.max_eq_right (Nat.le_of_lt hhigh)
    rw [hmax]
    omega

section EpsilonExponent

universe u v

/-- Equality at the central point propagates to all s once the two epsilon
factors have the same conductor exponent. The function called factor abstracts
the common q^(S(1/2-s)) multiplier used at the end of Theorem 8.4. -/
theorem equality_from_midpoint_and_common_exponent
    {S : Type u} {R : Type v} [Mul R]
    (eps₁ eps₂ factor : S → R) (s₀ : S)
    (h₁ : ∀ s, eps₁ s = eps₁ s₀ * factor s)
    (h₂ : ∀ s, eps₂ s = eps₂ s₀ * factor s)
    (hmid : eps₁ s₀ = eps₂ s₀) :
    ∀ s, eps₁ s = eps₂ s := by
  intro s
  rw [h₁ s, h₂ s, hmid]

end EpsilonExponent

end GL3LLC
