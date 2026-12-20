import GL3LLC.FourierCriticalProduct
import GL3LLC.FourierCycleCoordinates
import GL3LLC.LaurentSupport

/-!
# Multiplicities of branches at finite critical points

Over a finite field, the order of the derivative in the local parameter at
a geometric point is the exponent of its monic irreducible factor downstairs.
-/

open scoped Polynomial LaurentSeries
namespace GL3LLC.Fourier
open Polynomial UniqueFactorizationMonoid

noncomputable section
variable {k K : Type} [Field k] [Field K]

private theorem rootMultiplicity_pow_simple (Q : K[X]) (hQ : Q ≠ 0) (a : K)
    (ha : rootMultiplicity a Q = 1) (n : ℕ) : rootMultiplicity a (Q ^ n) = n := by
  induction n with
  | zero =>
    rw [pow_zero, rootMultiplicity_eq_zero (by simp [IsRoot])]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQ) hQ), ih, ha]

section Extension

variable [Algebra k K]

/-- The branch in the coordinate centered at a, with the target translated
so that the critical value becomes zero. -/
def branchPolynomial (f : k[X]) (a : K) : K[X] :=
  (f.map (algebraMap k K)).comp (X + C a) - C (aeval a f)

def branchSeries (f : k[X]) (a : K) : K⸨X⸩ :=
  polynomialEval K (branchPolynomial f a)

theorem branchPolynomial_zero (f : k[X]) (a : K) : (branchPolynomial f a).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, branchPolynomial, eval_sub, eval_comp, eval_add, eval_X,
    eval_C, zero_add, eval_C, eval_map, aeval_def, sub_self]

theorem branchPolynomial_derivative (f : k[X]) (a : K) :
    derivative (branchPolynomial f a) =
      ((derivative f).map (algebraMap k K)).comp (X + C a) := by
  rw [branchPolynomial, derivative_sub, derivative_C, sub_zero, derivative_comp,
    derivative_add, derivative_C, derivative_X, add_zero, one_mul, derivative_map]

theorem critical_root_ne_zero {H P : k[X]} (hP : P ∈ criticalFactors H)
    (a : K) (ha : aeval a P = 0) : a ≠ 0 := by
  obtain ⟨hm,hi,_,hx,_⟩ := criticalFactors_spec hP
  intro h
  subst a
  exact hx ((minpoly.eq_of_irreducible_of_monic hi ha hm).trans (minpoly.zero k K))

/-- Over a perfect base field each irreducible factor has only simple
geometric roots. The complementary factor is nonvanishing at those roots. -/
theorem rootMultiplicity_map_eq_criticalMultiplicity [PerfectField k]
    (H P : k[X]) (hH : H ≠ 0) (hm : P.Monic) (hi : Irreducible P)
    (a : K) (ha : aeval a P = 0) :
    rootMultiplicity a (H.map (algebraMap k K)) = criticalMultiplicity H P := by
  classical
  have hj := (algebraMap k K).injective
  have hpm := (Polynomial.map_ne_zero_iff hj).mpr hi.ne_zero
  have hsimple : rootMultiplicity a (P.map (algebraMap k K)) = 1 := by
    refine le_antisymm (rootMultiplicity_le_one_of_separable
      (PerfectField.separable_of_irreducible hi).map a) ((rootMultiplicity_pos hpm).mpr ?_)
    rwa [IsRoot, eval_map, ← aeval_def]
  obtain ⟨Q,hQ,hnd⟩ := (FiniteMultiplicity.of_not_isUnit hi.not_isUnit hH).exists_eq_pow_mul_and_not_dvd
  have hn : ¬ (Q.map (algebraMap k K)).IsRoot a := by
    rw [IsRoot, eval_map, ← aeval_def]
    intro h
    apply hnd
    rw [minpoly.eq_of_irreducible_of_monic hi ha hm]
    exact minpoly.dvd k a h
  have he : multiplicity P H = criticalMultiplicity H P := by
    rw [multiplicity_eq_count_normalizedFactors hi hH,
      (normalize_eq_self_iff_monic hi.ne_zero).mpr hm]
    rfl
  have hf := (Polynomial.map_ne_zero_iff hj).mpr hH
  have hfmt : H.map (algebraMap k K) =
      (P.map (algebraMap k K)) ^ multiplicity P H * Q.map (algebraMap k K) :=
    (congrArg (Polynomial.map (algebraMap k K)) hQ).trans
      (by rw [Polynomial.map_mul, Polynomial.map_pow])
  rw [hfmt] at hf ⊢
  rw [rootMultiplicity_mul hf, rootMultiplicity_eq_zero hn, add_zero,
    rootMultiplicity_pow_simple _ hpm a hsimple, he]

end Extension

theorem polynomialEval_order (P : K[X]) :
    (polynomialEval K P).order = (rootMultiplicity 0 P : ℤ) := by
  rw [rootMultiplicity_eq_natTrailingDegree, map_zero, add_zero, comp_X]
  by_cases hp : P = 0
  · simp [hp]
  rw [polynomialEval_eq_coe]
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]
    exact trailingCoeff_nonzero_iff_nonzero.mpr hp
  refine le_of_not_gt fun h => polynomialEval_ne_zero P hp ?_
  rw [polynomialEval_eq_coe]
  apply HahnSeries.coeff_order_eq_zero.mp
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  · rw [Polynomial.coeff_coe]
    exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)

theorem polynomialEval_derivative (P : K[X]) :
    LaurentSeries.derivative K (polynomialEval K P) = polynomialEval K (derivative P) := by
  rw [polynomialEval_eq_coe, polynomialEval_eq_coe]
  apply HahnSeries.ext
  funext i
  rw [LaurentSupport.derivative_coeff]
  rcases lt_trichotomy i (-1) with hi | rfl | hi
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (by omega), if_pos (by omega), mul_zero]
  · rw [Int.cast_neg, Int.cast_one, neg_add_cancel, zero_mul,
      PowerSeries.coeff_coe, if_pos (by omega)]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  rw [← Nat.cast_add_one, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
    Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_derivative, Int.cast_natCast, mul_comm]

theorem polynomialEval_order_pos (P : K[X]) (hp : P ≠ 0) (h0 : P.coeff 0 = 0) :
    0 < (polynomialEval K P).order := by
  rw [polynomialEval_order, Int.natCast_pos]
  apply (rootMultiplicity_pos hp).mpr
  rwa [IsRoot, ← coeff_zero_eq_eval_zero]

theorem critical_polynomial_order [PerfectField k] [Algebra k K]
    (f P : k[X]) (hP : P ∈ criticalFactors (derivative f)) (a : K) (ha : aeval a P = 0) :
    derivative (branchPolynomial f a) ≠ 0 ∧
    rootMultiplicity 0 (derivative (branchPolynomial f a)) =
      criticalMultiplicity (derivative f) P := by
  have hd : derivative f ≠ 0 := by
    intro h
    simp [h, criticalFactors] at hP
  obtain ⟨hm,hi,_⟩ := criticalFactors_spec hP
  rw [branchPolynomial_derivative, ← rootMultiplicity_eq_rootMultiplicity]
  exact ⟨comp_X_add_C_eq_zero_iff.not.mpr
    ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hd),
    rootMultiplicity_map_eq_criticalMultiplicity _ P hd hm hi a ha⟩

/-- The order of the derivative in the translated parameter, including
its identification with the exponent in the polynomial factorization. -/
theorem critical_order [PerfectField k] [Algebra k K]
    (f P : k[X]) (hP : P ∈ criticalFactors (derivative f)) (a : K) (ha : aeval a P = 0) :
    a ≠ 0 ∧ (branchPolynomial f a).coeff 0 = 0 ∧
    derivative (branchPolynomial f a) ≠ 0 ∧
    rootMultiplicity 0 (derivative (branchPolynomial f a)) =
      criticalMultiplicity (derivative f) P ∧
    0 < (branchSeries f a).order ∧
    LaurentSeries.derivative K (branchSeries f a) ≠ 0 ∧
    (LaurentSeries.derivative K (branchSeries f a)).order =
      (criticalMultiplicity (derivative f) P : ℤ) := by
  obtain ⟨hd,he⟩ := critical_polynomial_order f P hP a ha
  have hn : branchPolynomial f a ≠ 0 := fun h => hd (by rw [h, map_zero])
  refine ⟨critical_root_ne_zero hP a ha, branchPolynomial_zero f a, hd, he,
    polynomialEval_order_pos _ hn (branchPolynomial_zero f a), ?_⟩
  rw [branchSeries, polynomialEval_derivative, polynomialEval_order, he]
  exact ⟨polynomialEval_ne_zero _ hd, rfl⟩

/-- The ramification index at a critical point is at least two and the
different exponent is at least the index minus one. -/
theorem critical_order_bounds [PerfectField k] [Algebra k K]
    (f P : k[X]) (hP : P ∈ criticalFactors (derivative f)) (a : K) (ha : aeval a P = 0) :
    2 ≤ (branchSeries f a).order ∧
    (branchSeries f a).order ≤ (criticalMultiplicity (derivative f) P : ℤ) + 1 := by
  obtain ⟨_,_,_,_,ht,hd,ho⟩ := critical_order f P hP a ha
  have hpos := (criticalFactors_spec hP).2.2.2.2
  constructor
  · have hz := HahnSeries.coeff_eq_zero_of_lt_order
      (show 0 < (LaurentSeries.derivative K (branchSeries f a)).order by omega)
    rw [LaurentSupport.derivative_coeff, Int.cast_zero, zero_add, zero_add, one_mul] at hz
    by_contra h
    rw [← show (branchSeries f a).order = 1 by omega, HahnSeries.coeff_order_eq_zero] at hz
    simp [hz] at ht
  · have hc := HahnSeries.coeff_order_eq_zero.not.mpr hd
    rw [LaurentSupport.derivative_coeff, ho] at hc
    exact HahnSeries.order_le_of_coeff_ne_zero (right_ne_zero_of_mul hc)

/-- At the closed point itself, use the canonical root in the residue field. -/
theorem critical_order_adjoinRoot [Finite k]
    (f P : k[X]) (hP : P ∈ criticalFactors (derivative f)) :
    letI : Fact (Irreducible P) := ⟨(criticalFactors_spec hP).2.1⟩
    let a := AdjoinRoot.root P
    a ≠ 0 ∧ (branchPolynomial f a).coeff 0 = 0 ∧
    derivative (branchPolynomial f a) ≠ 0 ∧
    rootMultiplicity 0 (derivative (branchPolynomial f a)) =
      criticalMultiplicity (derivative f) P ∧
    0 < (branchSeries f a).order ∧
    LaurentSeries.derivative (AdjoinRoot P) (branchSeries f a) ≠ 0 ∧
    (LaurentSeries.derivative (AdjoinRoot P) (branchSeries f a)).order =
      (criticalMultiplicity (derivative f) P : ℤ) := by
  letI : Fact (Irreducible P) := ⟨(criticalFactors_spec hP).2.1⟩
  exact critical_order f P hP (AdjoinRoot.root P) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

end
end GL3LLC.Fourier
