import GL3LLC.CubicQuadraticGauss

/-!
# Residue sums for the even automorphic factors

In the core case of thm:general-automorphic-factors, the quadratic phase
on the trace-zero plane depends only on the first coordinate difference.
In the scalar case the three diagonal coordinates vary independently.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicGaussian

variable (k : Type*) [Field k]

abbrev Plane := {x : Fin 3 → k // ∑ i, x i = 0}

/-- Coordinates on the trace-zero plane given by the difference and the second entry. -/
def planeEquiv : Plane k ≃ k × k where
  toFun x := (x.val 0 - x.val 1, x.val 1)
  invFun p := ⟨![p.1 + p.2, p.2, -(p.1 + p.2 + p.2)], by
    rw [Fin.sum_univ_three]
    exact add_neg_cancel _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact sub_add_cancel _ _
    · rfl
    · change -(x.val 0 - x.val 1 + x.val 1 + x.val 1) = x.val 2
      rw [sub_add_cancel]
      exact (neg_eq_of_add_eq_zero_right ((Fin.sum_univ_three x.val).symm.trans x.property))
  right_inv p := by
    exact Prod.ext (add_sub_cancel_right _ _) rfl

@[simp] theorem planeEquiv_fst (x : Plane k) :
    (planeEquiv k x).1 = x.val 0 - x.val 1 := rfl

/-- The characteristic-three quadratic form on the plane has rank at most one. -/
theorem plane_phase [CharP k 3] (c : k) (x : Plane k) :
    c / 2 * (x.val 0 * x.val 1 + x.val 1 * x.val 2 + x.val 2 * x.val 0) =
      c * (x.val 0 - x.val 1) ^ 2 := by
  have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have htwo : (2 : k) = -1 := by linear_combination hthree
  have hx : x.val 2 = -(x.val 0 + x.val 1) :=
    (neg_eq_of_add_eq_zero_right ((Fin.sum_univ_three x.val).symm.trans x.property)).symm
  rw [hx, htwo, div_neg, div_one]
  linear_combination c * x.val 0 * x.val 1 * hthree

variable [Fintype k]

open scoped Classical

/-- Each value of the difference occurs once for every choice of second entry. -/
theorem sum_plane (f : k → ℂ) :
    ∑ x : Plane k, f (x.val 0 - x.val 1) = (Fintype.card k : ℂ) * ∑ y : k, f y := by
  rw [Fintype.sum_equiv (planeEquiv k) (fun x => f (x.val 0 - x.val 1)) (fun p => f p.1)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The normalized even core sum is the manuscript Gaussian, including at zero. -/
theorem normalized_plane [CharP k 3] (Psi : FiniteAddChar k) (c : k) :
    (Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ ^ 3 *
      (∑ x : Plane k, Psi (c / 2 *
        (x.val 0 * x.val 1 + x.val 1 * x.val 2 + x.val 2 * x.val 0))) =
      CubicQuadraticGauss.G k Psi c := by
  simp only [plane_phase, CubicQuadraticGauss.G]
  rw [sum_plane k (fun y => Psi (c * y ^ 2))]
  have hs : (Real.sqrt (Fintype.card k : ℝ) : ℂ) ^ 2 = Fintype.card k := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hn : (Real.sqrt (Fintype.card k : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [← hs]
  field_simp

/-- Changing the uniformizer scales the leading coefficient by an even power,
which is absorbed by a change of variable in the Gaussian. -/
theorem G_mul_even_pow (Psi : FiniteAddChar k) (c : k) (u : kˣ)
    {m : ℕ} (hm : Even m) :
    CubicQuadraticGauss.G k Psi (c * (u : k) ^ m) = CubicQuadraticGauss.G k Psi c := by
  obtain ⟨r, rfl⟩ := hm
  unfold CubicQuadraticGauss.G
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm (u ^ r)) _ _ fun x => ?_
  change Psi (c * (u : k) ^ (r + r) * x ^ 2) = Psi (c * (↑(u ^ r) * x) ^ 2)
  rw [Units.val_pow_eq_pow_val, mul_pow, sq ((u : k) ^ r), pow_add, mul_assoc]

omit [Field k] in
/-- The normalized scalar sum on the full graded diagonal is the cube of the
one-variable normalized sum. -/
theorem normalized_diagonal (f : k → ℂ) :
    (Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ ^ 3 *
      (∑ x : Fin 3 → k, ∏ i, f (x i)) =
      ((Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ * ∑ y : k, f y) ^ 3 := by
  rw [← Fintype.prod_sum (fun _ : Fin 3 => f), mul_pow]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GL3LLC.AutomorphicGaussian
