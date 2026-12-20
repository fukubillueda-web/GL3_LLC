import GL3LLC.BoundaryTameDescent

import Mathlib.Tactic

namespace GL3LLC.BoundaryTameDescent

noncomputable section

/-! The manuscript's boundary quartic is the projectivized form of the
additive leading-root equation.  This file proves the characteristic-three
algebra used in that identification; it does not assume a field extension or
the existence of a splitting field. -/

theorem boundary_quartic_substitution_identity
    {K : Type*} [Field K] [CharP K 3]
    (s A c : K) :
    (s + c ^ 2) ^ 4 - s * (s + c ^ 2) ^ 3 + A ^ 2 =
      c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h4 : (4 : K) = 1 := by
    calc
      (4 : K) = 3 + 1 := by norm_num
      _ = 1 := by rw [h3]; ring
  calc
    (s + c ^ 2) ^ 4 - s * (s + c ^ 2) ^ 3 + A ^ 2 =
        c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2 +
        3 * (s ^ 3 * c ^ 2 + s ^ 2 * c ^ 4) := by
      ring_nf
      simp [h3, h4]
    _ = c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2 := by rw [h3]; ring

theorem boundary_quartic_of_nonzero_additive_root
    {K : Type*} [Field K] [CharP K 3]
    {s A c : K} (hc : c ≠ 0)
    (hroot : boundaryAdditiveEquation s A c = 0) :
    (s + c ^ 2) ^ 4 - s * (s + c ^ 2) ^ 3 + A ^ 2 = 0 := by
  rw [boundary_quartic_substitution_identity]
  have hfactor :
      boundaryAdditiveEquation s A c =
        c * (c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2) := by
    simp only [boundaryAdditiveEquation]
    ring
  rw [hfactor] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left hc

theorem boundary_additive_root_iff_boundary_quartic_root
    {K : Type*} [Field K] [CharP K 3]
    {s A c : K} (hc : c ≠ 0) :
    boundaryAdditiveEquation s A c = 0 ↔
      (s + c ^ 2) ^ 4 - s * (s + c ^ 2) ^ 3 + A ^ 2 = 0 := by
  constructor
  · exact boundary_quartic_of_nonzero_additive_root hc
  · intro hquartic
    have hfactor :
        boundaryAdditiveEquation s A c =
          c * (c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2) := by
      simp only [boundaryAdditiveEquation]
      ring
    rw [hfactor]
    have hinner : c ^ 8 + s ^ 3 * c ^ 2 + A ^ 2 = 0 := by
      rw [← boundary_quartic_substitution_identity]
      exact hquartic
    rw [hinner, mul_zero]

def boundaryAdditivePolynomial
    {K : Type*} [Field K] (s A : K) : Polynomial K :=
  Polynomial.X ^ 9 + Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
    Polynomial.C (A ^ 2) * Polynomial.X

theorem boundaryAdditivePolynomial_eval
    {K : Type*} [Field K] (s A c : K) :
    (boundaryAdditivePolynomial s A).eval c =
      boundaryAdditiveEquation s A c := by
  simp [boundaryAdditivePolynomial, boundaryAdditiveEquation]

theorem boundaryAdditivePolynomial_derivative_char_three
    {K : Type*} [Field K] [CharP K 3] (s A : K) :
    (boundaryAdditivePolynomial s A).derivative = Polynomial.C (A ^ 2) := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h9 : (9 : K) = 0 := by
    calc
      (9 : K) = 3 * 3 := by norm_num
      _ = 0 := by rw [h3]; ring
  simp only [boundaryAdditivePolynomial, Polynomial.derivative_add,
    Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X_pow]
  simp [h3, h9]

theorem boundaryAdditivePolynomial_separable_of_nonzero_A
    {K : Type*} [Field K] [CharP K 3] {s A : K} (hA : A ≠ 0) :
    (boundaryAdditivePolynomial s A).derivative ≠ 0 := by
  rw [boundaryAdditivePolynomial_derivative_char_three]
  exact Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hA)

/-! The additive root-plane package is not merely a nine-element source of
roots.  Once the coefficient `A` is nonzero, the degree-nine polynomial has
no room for any further roots (counted without multiplicity), so the plane
exhausts its root multiset. -/

theorem boundaryAdditivePolynomial_roots_eq_rootPlane
    {K : Type*} [Field K] [CharP K 3] {s A : K} (hA : A ≠ 0)
    (P : BoundaryLeadingRootPlane K s A) :
    (boundaryAdditivePolynomial s A).roots = P.rootSet.val := by
  classical
  have hp : boundaryAdditivePolynomial s A ≠ 0 := by
    intro hzero
    have hderivzero : (boundaryAdditivePolynomial s A).derivative = 0 := by
      rw [hzero]
      simp
    exact boundaryAdditivePolynomial_separable_of_nonzero_A hA hderivzero
  refine Polynomial.roots_eq_of_degree_le_card_of_ne_zero ?_ ?_ hp
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [boundaryAdditivePolynomial_eval]
    exact P.root_equation y
  · have hdeg : (boundaryAdditivePolynomial s A).natDegree = 9 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      ·
        have h3 : (Polynomial.C (s ^ 3) * Polynomial.X ^ 3).natDegree ≤ 3 :=
          (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_pow_le 3)
        have h1 : (Polynomial.C (A ^ 2) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans
            Polynomial.natDegree_X_le
        have hsum :
            (Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
              Polynomial.C (A ^ 2) * Polynomial.X).natDegree ≤ 9 :=
          (Polynomial.natDegree_add_le _ _).trans
              (max_le h3 (h1.trans (by norm_num))) |>.trans
            (by norm_num)
        have htotal :
            (Polynomial.X ^ 9 +
              (Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
                Polynomial.C (A ^ 2) * Polynomial.X)).natDegree ≤ 9 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le 9) hsum)
        simpa [boundaryAdditivePolynomial, add_assoc] using htotal
      · change
          (Polynomial.X ^ 9 + Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
              Polynomial.C (A ^ 2) * Polynomial.X).coeff 9 ≠ 0
        rw [Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X]
        norm_num
    rw [Polynomial.degree_eq_natDegree hp, hdeg]
    have hcard : P.rootSet.card = 9 := P.card_rootSet
    exact_mod_cast hcard.ge

end

end GL3LLC.BoundaryTameDescent
