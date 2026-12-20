import GL3LLC.StrictCoordinates

/-!
# The cubic equation and depressed parameters

The parameter generates the extension because its order is prime to three.
Its minimal polynomial records the trace, the second coefficient and the
norm, with no separability condition. Translating the polynomial computes
the norm of any scalar shift.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.CubicParameter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

/-- The second elementary symmetric coefficient of the cubic parameter. -/
noncomputable def second : F := (minpoly F A.β).coeff 1

private theorem norm_of_generator (x : A.E) (hx : Algebra.adjoin F ({x} : Set A.E) = ⊤) :
    Algebra.norm F x = -(minpoly F x).coeff 0 := by
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral x) hx
  have hd : b.dim = 3 := b.finrank.symm.trans A.degree
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [hd] at h
  norm_num [b] at h
  exact h

variable (hp : ¬ 3 ∣ m)

include hp

theorem minpoly_degree : (minpoly F A.β).natDegree = 3 :=
  CubicDifferent.minpoly_natDegree_eq_three F A.E A.β (A.minimal hp).1 A.degree

theorem trace_coeff_two : Algebra.trace F A.E A.β = -(minpoly F A.β).coeff 2 := by
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral A.β) (A.minimal hp).1
  have h : Algebra.trace F A.E A.β = -(minpoly F A.β).nextCoeff :=
    b.trace_gen_eq_nextCoeff_minpoly
  rwa [nextCoeff_of_natDegree_pos (by rw [A.minpoly_degree hp]; decide),
    A.minpoly_degree hp] at h

/-- All coefficients of the general minimal polynomial. -/
theorem minpoly_cubic :
    minpoly F A.β = X ^ 3 + C A.second * X -
      C (Algebra.trace F A.E A.β) * X ^ 2 - C (Algebra.norm F A.β) := by
  have hlead : (minpoly F A.β).coeff 3 = 1 := by
    rw [← A.minpoly_degree hp]
    exact (minpoly.monic (Algebra.IsIntegral.isIntegral A.β)).coeff_natDegree
  rw [A.trace_coeff_two hp, A.norm_of_generator A.β (A.minimal hp).1]
  refine ((minpoly F A.β).as_sum_range_C_mul_X_pow' (n := 4)
    (by rw [A.minpoly_degree hp]; decide)).trans ?_
  norm_num [Finset.sum_range_succ, hlead, second]
  ring

theorem cubic_relation :
    A.β ^ 3 + algebraMap F A.E A.second * A.β -
      algebraMap F A.E (Algebra.trace F A.E A.β) * A.β ^ 2 =
      algebraMap F A.E (Algebra.norm F A.β) := by
  have h := minpoly.aeval F A.β
  rw [A.minpoly_cubic hp] at h
  simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, sub_eq_zero] using h

/-- Derivative at the generator, before imposing the depressed equation. -/
theorem derivative_eval :
    aeval A.β (derivative (minpoly F A.β)) =
      3 * A.β ^ 2 - 2 * algebraMap F A.E (Algebra.trace F A.E A.β) * A.β +
        algebraMap F A.E A.second := by
  rw [A.minpoly_cubic hp]
  norm_num [derivative_X_pow, derivative_C_mul, map_ofNat]
  ring

variable (N s : F) (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N)

include he

theorem depressed_minpoly : minpoly F A.β = X ^ 3 + C s * X - C N := by
  have hint : IsIntegral F A.β := Algebra.IsIntegral.isIntegral _
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) ?_ (minpoly.dvd F A.β ?_) ?_
  · rw [add_sub_assoc]
    apply monic_X_pow_add
    compute_degree!
  · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, sub_eq_zero, he]
  · rw [A.minpoly_degree hp]
    compute_degree!

theorem depressed_second : A.second = s := by
  rw [second, A.depressed_minpoly hp N s he]
  norm_num [coeff_X_pow, coeff_C_mul_X, coeff_C]

theorem depressed_trace : Algebra.trace F A.E A.β = 0 := by
  rw [A.trace_coeff_two hp, A.depressed_minpoly hp N s he]
  norm_num [coeff_X_pow, coeff_C_mul_X, coeff_C]

theorem depressed_derivative_eval :
    aeval A.β (derivative (minpoly F A.β)) = 3 * A.β ^ 2 + algebraMap F A.E s := by
  rw [A.derivative_eval hp, A.depressed_trace hp N s he, A.depressed_second hp N s he]
  simp

/-- The norm polynomial for every scalar translate of a depressed generator. -/
theorem depressed_norm (c : F) :
    Algebra.norm F (A.β + algebraMap F A.E c) = N + s * c + c ^ 3 := by
  have hgen : Algebra.adjoin F ({A.β + algebraMap F A.E c} : Set A.E) = ⊤ := by
    apply top_unique
    rw [← (A.minimal hp).1]
    apply Algebra.adjoin_singleton_le
    have hx : A.β + algebraMap F A.E c ∈
        Algebra.adjoin F ({A.β + algebraMap F A.E c} : Set A.E) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    simpa using sub_mem hx ((Algebra.adjoin F
      ({A.β + algebraMap F A.E c} : Set A.E)).algebraMap_mem c)
  rw [A.norm_of_generator _ hgen, minpoly.add_algebraMap, A.depressed_minpoly hp N s he,
    coeff_zero_eq_eval_zero, eval_comp]
  simp
  ring

end GL3LLC.CubicParameter
