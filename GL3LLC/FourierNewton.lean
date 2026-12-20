import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Newton sums for reciprocal polynomial phases

The recursion is integral, so it applies unchanged in positive
characteristic. For a product of linear factors, the coefficient
identity is obtained by telescoping the products with one factor
removed. This permits repeated roots and arbitrary residue characteristic.
-/

open Polynomial Finset

namespace GL3LLC.FourierNewton

noncomputable section

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {N : ℕ}

/-- Newton sums for the normalized coefficients of a monic polynomial,
indexed starting at one. The unused term at zero is set to zero. -/
def s (q : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => -(∑ i : Fin j, q (j - i.val) * s q (i.val + 1)) - ↑(j + 1) * q (j + 1)
termination_by j => j
decreasing_by omega

@[simp] theorem s_zero (q : ℕ → R) : s q 0 = 0 := by rw [s]

theorem s_succ (q : ℕ → R) (j : ℕ) :
    s q (j + 1) = -(∑ i ∈ range j, q (j - i) * s q (i + 1)) -
      ((j + 1 : ℕ) : R) * q (j + 1) := by
  rw [s, Fin.sum_univ_eq_sum_range (fun i => q (j - i) * s q (i + 1))]

theorem s_congr {q q' : ℕ → R} (j : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ j → q i = q' i) : s q j = s q' j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [s_succ, s_succ, h (j + 1) (by omega) le_rfl]
      congr 2
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [h (j - i) (by omega) (by omega), ih (i + 1) (by omega)
        (fun k hk hk' => h k hk (by omega))]

theorem s_last (q : ℕ → R) (j : ℕ) :
    s q j = s (Function.update q j 0) j - (j : R) * q j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [s_succ, s_succ, Function.update_self, mul_zero, sub_zero]
    congr 2
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Function.update_of_ne (show j - i ≠ j + 1 by omega)]
    congr 1
    exact s_congr _ fun k _ hk => (Function.update_of_ne (show k ≠ j + 1 by omega) _ _).symm

theorem map_s (f : R →+* S) (q : ℕ → R) (j : ℕ) : f (s q j) = s (f ∘ q) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [s_succ, s_succ, map_sub, map_neg, map_mul, map_natCast, map_sum]
      congr 2
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [map_mul, ih (i + 1) (by omega)]
      rfl

/-- A polynomial with no constant term. -/
def poly (a : ℕ → R) (n : ℕ) : R[X] :=
  ∑ i ∈ range n, C (a (i + 1)) * X ^ (i + 1)

theorem poly_map (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    (poly a n).map f = poly (f ∘ a) n := by
  simp [poly, Polynomial.map_sum]

/-- Its phase expressed through the Newton sums. -/
def phase (a q : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range n, a (i + 1) * s q (i + 1)

theorem phase_congr (a : ℕ → R) {q q' : ℕ → R} (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n → q i = q' i) : phase a q n = phase a q' n := by
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [s_congr (q' := q') (i + 1) (fun k hk hk' => h k hk (by omega))]

theorem phase_succ (a q : ℕ → R) (n : ℕ) :
    phase a q (n + 1) = phase a q n + a (n + 1) * s q (n + 1) :=
  sum_range_succ _ _

theorem phase_last (a q : ℕ → R) (n : ℕ) :
    phase a q n = phase a (Function.update q n 0) n - (n : R) * a n * q n := by
  cases n with
  | zero => simp [phase]
  | succ n =>
    rw [phase_succ, phase_succ, phase_congr a (q' := Function.update q (n + 1) 0) n
      (fun i _ hi => (Function.update_of_ne (show i ≠ n + 1 by omega) _ _).symm),
      s_last q (n + 1)]
    ring

/-- In the part of the phase after the last coordinate is set to zero,
only the strictly lower coordinates matter. -/
theorem phase_truncated_congr (a : ℕ → R) {q q' : ℕ → R} (n : ℕ)
    (h : ∀ i, 1 ≤ i → i < n → q i = q' i) :
    phase a (Function.update q n 0) n = phase a (Function.update q' n 0) n := by
  apply phase_congr
  intro i hi hin
  rcases hin.eq_or_lt with rfl | hl
  · simp
  rw [Function.update_of_ne hl.ne, Function.update_of_ne hl.ne, h _ hi hl]

/-- Separate the common coefficient in the multiplicative and additive
phases when their lengths are `d` and `n`, respectively. -/
theorem phase_split (a p : ℕ → K) (d n : ℕ) :
    let q' := fun i => p (d + n - i) / p (d + n)
    phase a q' n = phase a (Function.update q' n 0) n -
      (n : K) * a n * (p d / p (d + n)) := by
  intro q'
  rw [phase_last]
  simp [q']

theorem map_phase (f : R →+* S) (a q : ℕ → R) (n : ℕ) :
    f (phase a q n) = phase (f ∘ a) (f ∘ q) n := by
  simp [phase, map_s]

/-- Polynomial associated to a tuple of points, with constant coefficient one. -/
def P (x : Fin N → R) : R[X] := ∏ i, (1 - C (x i) * X)

theorem P_coeff_zero (x : Fin N → R) : (P x).coeff 0 = 1 := by
  simp [P, coeff_zero_eq_eval_zero, eval_prod]

theorem P_map (f : R →+* S) (x : Fin N → R) :
    (P x).map f = P (f ∘ x) := by
  simp [P, Polynomial.map_prod]

variable (x : Fin N → K)

/-- The signed elementary coefficients of the reciprocal tuple. -/
def q (d : ℕ) : K := (P x).coeff (N - d) / (P x).coeff N

theorem map_q {L : Type} [Field L] (f : K →+* L) (d : ℕ) :
    f (q x d) = q (f ∘ x) d := by
  rw [q, q, map_div₀, ← P_map, coeff_map, coeff_map]

private theorem degree_factor (c : K) : (1 - C c * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

theorem P_coeff_top : (P x).coeff N = ∏ i, -(x i) := by
  simpa only [P, card_univ, Fintype.card_fin, mul_one, coeff_sub, coeff_one,
    coeff_C_mul_X, ↓reduceIte, one_ne_zero, zero_sub] using
      coeff_prod_of_natDegree_le univ (fun i => 1 - C (x i) * X) 1
        (fun i _ => degree_factor (x i))

theorem P_coeff_top_ne_zero (hx : ∀ i, x i ≠ 0) : (P x).coeff N ≠ 0 := by
  rw [P_coeff_top]
  exact prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hx i)

theorem q_zero (hx : ∀ i, x i ≠ 0) : q x 0 = 1 :=
  div_self (P_coeff_top_ne_zero x hx)

private def omitFactor (i : Fin N) : K[X] :=
  ∏ j ∈ univ.erase i, (1 - C (x j) * X)

private theorem factor_mul (i : Fin N) :
    (1 - C (x i) * X) * omitFactor x i = P x :=
  mul_prod_erase univ (fun j => 1 - C (x j) * X) (mem_univ i)

private theorem omitFactor_top (i : Fin N) : (omitFactor x i).coeff N = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have h : ∑ j ∈ univ.erase i, (1 - C (x j) * X).natDegree ≤
      ∑ _j ∈ univ.erase i, (1 : ℕ) := sum_le_sum fun j _ => degree_factor (x j)
  refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans h) ?_
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin]
  have := i.isLt
  omega

private theorem coeff_step (i : Fin N) (r : ℕ) :
    (P x).coeff (r + 1) = (omitFactor x i).coeff (r + 1) - x i * (omitFactor x i).coeff r := by
  rw [← factor_mul x i, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]

/-- The logarithmic derivative without denominators. -/
private theorem sum_omitFactor :
    (∑ i, omitFactor x i) = (N : K[X]) * P x - X * derivative (P x) := by
  have h : derivative (P x) = ∑ i, omitFactor x i * (-C (x i)) := by
    simp [P, derivative_prod_finset, derivative_sub, omitFactor]
  have hh : (N : K[X]) * P x = ∑ _i : Fin N, P x := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h, hh, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← factor_mul x i]
  ring

private theorem sum_omitFactor_coeff (j : ℕ) (hj : j ≤ N) :
    (∑ i, (omitFactor x i).coeff (N - j)) = j * (P x).coeff (N - j) := by
  have hh (a : ℕ) : (X * derivative (P x)).coeff a = a * (P x).coeff a := by
    cases a with
    | zero => simp
    | succ a =>
      rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [← finsetSum_coeff, sum_omitFactor, coeff_sub, coeff_natCast_mul, hh, Nat.cast_sub hj]
  ring

/-- The contribution from one point telescopes up to the leading term
of the product with that point omitted. -/
private theorem sum_point (hx : ∀ i, x i ≠ 0) (i : Fin N) (j : ℕ) (hj : j ≤ N) :
    (∑ r ∈ range j, (P x).coeff (N - j + (r + 1)) * (x i)⁻¹ ^ (r + 1)) =
      -(omitFactor x i).coeff (N - j) := by
  let g (r : ℕ) := (omitFactor x i).coeff (N - j + r) * (x i)⁻¹ ^ r
  calc
    _ = ∑ r ∈ range j, (g (r + 1) - g r) := by
      apply sum_congr rfl
      intro r _
      dsimp only [g]
      rw [← Nat.add_assoc, coeff_step, sub_mul, mul_assoc (x i), mul_left_comm (x i),
        pow_succ', ← mul_assoc (x i), mul_inv_cancel₀ (hx i), one_mul]
    _ = _ := by
      rw [sum_range_sub]
      simp [g, Nat.sub_add_cancel hj, omitFactor_top]

/-- Newton's identity before solving for the last power sum. -/
theorem newton (hx : ∀ i, x i ≠ 0) (j : ℕ) (hj : j ≤ N) :
    (∑ r ∈ range j, q x (j - (r + 1)) * (∑ i, (x i)⁻¹ ^ (r + 1))) =
      -(j : K) * q x j := by
  have hn := P_coeff_top_ne_zero x hx
  have hmul (d : ℕ) : q x d * (P x).coeff N = (P x).coeff (N - d) := div_mul_cancel₀ _ hn
  apply mul_right_cancel₀ hn
  rw [sum_mul, mul_assoc (-(j : K)), hmul]
  calc
    _ = ∑ r ∈ range j, ∑ i, (P x).coeff (N - j + (r + 1)) * (x i)⁻¹ ^ (r + 1) := by
      apply sum_congr rfl
      intro r hr
      have := mem_range.mp hr
      rw [mul_right_comm, hmul,
        show N - (j - (r + 1)) = N - j + (r + 1) by omega, Finset.mul_sum]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_point x hx _ j hj]
      rw [sum_neg_distrib, sum_omitFactor_coeff x j hj, neg_mul]

/-- Power sums of the reciprocal points are the Newton polynomials in
the coefficients read from the high-degree end. -/
theorem sum_inv_pow (hx : ∀ i, x i ≠ 0) (j : ℕ) (hj : 1 ≤ j) (hN : j ≤ N) :
    (∑ i, (x i)⁻¹ ^ j) = s (q x) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h := newton x hx (j + 1) hN
      rw [sum_range_succ, Nat.sub_self, q_zero x hx, one_mul, neg_mul] at h
      have he : (∑ r ∈ range j, q x (j + 1 - (r + 1)) * (∑ i, (x i)⁻¹ ^ (r + 1))) =
          ∑ r ∈ range j, q x (j - r) * s (q x) (r + 1) := by
        apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        rw [Nat.add_sub_add_right, ih (r + 1) (by omega) (by omega) (by omega)]
      rw [he] at h
      rw [s_succ, sub_eq_add_neg, eq_neg_add_iff_add_eq]
      exact h

/-- Evaluation of a polynomial with no constant coefficient, summed
over the reciprocal tuple. -/
theorem sum_eval_inv (hx : ∀ i, x i ≠ 0) (a : ℕ → K) (n : ℕ) (hn : n ≤ N) :
    (∑ i, (poly a n).eval (x i)⁻¹) = phase a (q x) n := by
  simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, phase]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [← Finset.mul_sum, sum_inv_pow x hx (j + 1) (by omega) (by omega)]

theorem sum_eval_inv_last (hx : ∀ i, x i ≠ 0) (a : ℕ → K) (n : ℕ) (hn : n ≤ N) :
    (∑ i, (poly a n).eval (x i)⁻¹) = phase a (Function.update (q x) n 0) n -
      (n : K) * a n * ((P x).coeff (N - n) / (P x).coeff N) := by
  rw [sum_eval_inv x hx a n hn, phase_last]
  rfl

/-- A cycle over an extension field whose coefficient tuple descends
to the base has a phase computed entirely over the base. -/
theorem sum_eval_inv_map {k : Type} [Field k] (hx : ∀ i, x i ≠ 0)
    (f : k →+* K) (p : ℕ → k) (hp : ∀ i, i ≤ N → f (p i) = (P x).coeff i)
    (a : ℕ → k) (n : ℕ) (hn : n ≤ N) :
    (∑ i, ((poly a n).map f).eval (x i)⁻¹) =
      f (phase a (fun j => p (N - j) / p N) n) := by
  rw [poly_map, sum_eval_inv x hx _ n hn, map_phase]
  apply phase_congr
  intro j _ _
  simp only [Function.comp_apply, map_div₀, hp _ (Nat.sub_le N j), hp N le_rfl, q]

end

end GL3LLC.FourierNewton
