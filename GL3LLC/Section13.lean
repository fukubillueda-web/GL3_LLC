import GL3LLC.Core
import Lean.Elab.Tactic.Omega

/-!
# Section 13: correction-character depth and precision

The construction of the correction character is representation-theoretic, but
its allowed truncation depth is governed by delicate integer inequalities.
This file checks those inequalities exactly.
-/

namespace GL3LLC

/-- The Swan conductor assigned to the correction character. -/
def correctionDepth (w m : Nat) : Nat :=
  3 * w - m

/-- The number of additive-jet coefficients retained in the finite
construction. -/
def correctionJetRadius (w m : Nat) : Nat :=
  correctionDepth w m / 3

/-- Arithmetic core of Lemma 13.3.
Under 2w <= m < 3w, w <= 3e, and 3 not dividing m, the correction depth
n_kappa=3w-m is positive, at most w, itself prime to three, and satisfies the
two finite-precision inequalities n_kappa+1 <= 3e and R+1 <= e. -/
theorem correction_character_precision
    {e w m : Nat}
    (hlo : 2 * w ≤ m)
    (hhi : m < 3 * w)
    (hw : w ≤ 3 * e)
    (hprime : ¬ 3 ∣ m) :
    let n := correctionDepth w m
    let R := correctionJetRadius w m
    0 < n ∧ n ≤ w ∧ ¬ 3 ∣ n ∧
      n + 1 ≤ 3 * e ∧ R + 1 ≤ e := by
  dsimp [correctionDepth, correctionJetRadius]
  have hnpos : 0 < 3 * w - m := by omega
  have hnle : 3 * w - m ≤ w := by omega
  have hnprime : ¬ 3 ∣ 3 * w - m := by
    intro hd
    rcases hd with ⟨q, hq⟩
    apply hprime
    refine ⟨w - q, ?_⟩
    omega
  have hn_ne_top : 3 * w - m ≠ 3 * e := by
    intro hne
    have hwe : w = 3 * e := by omega
    apply hprime
    refine ⟨2 * e, ?_⟩
    omega
  have hn1 : (3 * w - m) + 1 ≤ 3 * e := by omega
  exact ⟨hnpos, hnle, hnprime, hn1, by omega⟩

/-! The valuation-theoretic form used by the local-field files has integer
parameters.  This is the same finite-precision calculation, with the floor
term omitted because the local correction-character construction only needs
the pole bound `n+1 <= 3e`. -/

theorem correction_character_precision_int
    {e w m : ℤ}
    (hlo : 2 * w ≤ m)
    (hhi : m < 3 * w)
    (hw : w ≤ 3 * e)
    (hprime : ¬ 3 ∣ m) :
    0 < 3 * w - m ∧
      3 * w - m ≤ w ∧
      ¬ 3 ∣ 3 * w - m ∧
      (3 * w - m) + 1 ≤ 3 * e := by
  have hnpos : 0 < 3 * w - m := by omega
  have hnle : 3 * w - m ≤ w := by omega
  have hnprime : ¬ 3 ∣ 3 * w - m := by
    intro hd
    rcases hd with ⟨q, hq⟩
    apply hprime
    refine ⟨w - q, ?_⟩
    omega
  have hn_ne_top : 3 * w - m ≠ 3 * e := by
    intro hne
    apply hprime
    refine ⟨w - e, ?_⟩
    omega
  have hn1 : (3 * w - m) + 1 ≤ 3 * e := by
    omega
  exact ⟨hnpos, hnle, hnprime, hn1⟩

/-- In the strict range 2w<m<3w, the correction depth is strictly below w.
This is the inequality used to make the norm/uniformizer correction invisible
and hence to prove triviality on F^x. -/
theorem correction_depth_strictly_below_w
    {w m : Nat} (hlo : 2 * w < m) (hhi : m < 3 * w) :
    correctionDepth w m < w ∧ correctionDepth w m + 1 ≤ w := by
  dsimp [correctionDepth]
  omega

/-- The norm error in degree 3 lies beyond the correction precision:
for j>=1 and n_kappa<=w one has 3j+w>n_kappa. -/
theorem norm_uniformizer_error_beyond_precision
    {j w n : Nat} (hj : 1 ≤ j) (hn : n ≤ w) :
    n < 3 * j + w := by
  omega

/-- The defining relation n_kappa=3w-m gives
n_kappa+m=3w whenever m<=3w. This is the integer form of
n_kappa congruent to -m modulo three used in the leading-unit calculation. -/
theorem correction_depth_add_parameter
    {w m : Nat} (hm : m ≤ 3 * w) :
    correctionDepth w m + m = 3 * w := by
  dsimp [correctionDepth]
  exact Nat.sub_add_cancel hm

/-- Consequently n_kappa+m is divisible by three. -/
theorem correction_depth_congruence
    {w m : Nat} (hm : m ≤ 3 * w) :
    3 ∣ correctionDepth w m + m := by
  rw [correction_depth_add_parameter hm]
  exact ⟨w, rfl⟩

end GL3LLC
