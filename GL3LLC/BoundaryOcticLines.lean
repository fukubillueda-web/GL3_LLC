import GL3LLC.BoundaryResidueRootPlane
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Projective lines of the additive octic root plane

For a quartic root over an algebraic closure, a square root after
translation satisfies the additive equation. Splitting of the additive
polynomial descends this representative to the original field.
The two choices of sign give exactly one projective line.
-/

namespace GL3LLC.BoundaryOcticLines

open Polynomial BoundaryConstruction BoundaryTameDescent BoundaryResidueRootPlane
open BoundaryTameSplittingCompletion2

variable {K : Type*} [Field K] [CharP K 3] (S B : K) (hB : B ≠ 0)
  (hsplit : (boundaryAdditivePolynomial S B).Splits)

omit [CharP K 3] in
theorem same_line_iff (x y : K) : S + x^2 = S + y^2 ↔ x = y ∨ x = -y := by
  rw [add_right_inj, sq_eq_sq_iff_eq_or_eq_neg]

omit [CharP K 3] in
theorem quartic_natDegree : (boundaryQuartic S B).natDegree = 4 := by
  have h : (C S * X^3).natDegree < (X^4 : K[X]).natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (by simp)
  have he := natDegree_sub_eq_left_of_natDegree_lt h
  rw [boundaryQuartic, natDegree_add_eq_left_of_natDegree_lt, he, natDegree_X_pow]
  rw [he, natDegree_C, natDegree_X_pow]
  decide

include hB in
theorem quartic_separable : (boundaryQuartic S B).Separable := by
  rw [separable_def', boundaryQuartic_derivative_char_three]
  refine ⟨C ((B^2)⁻¹), -C ((B^2)⁻¹) * (X - C S), ?_⟩
  have he : C ((B^2)⁻¹) * C (B^2) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hB), C_1]
  unfold boundaryQuartic
  linear_combination he

theorem additive_mem_iff (x : K) (hx : x ≠ 0) :
    x ∈ (boundaryAdditivePolynomial S B).rootSet K ↔
      (S+x^2)^4 - S*(S+x^2)^3 + B^2 = 0 := by
  rw [mem_rootSet_of_ne (boundaryAdditivePolynomial_monic S B).ne_zero,
    ← eval_map_algebraMap]
  simpa only [Algebra.algebraMap_self, map_id, boundaryAdditivePolynomial_eval] using
    (boundary_additive_root_iff_boundary_quartic_root (s := S) (A := B) hx)

include hB hsplit in
private theorem lift (u : AlgebraicClosure K)
    (hu : u^4 - algebraMap K _ S * u^3 + (algebraMap K _ B)^2 = 0) :
    ∃ x ∈ (boundaryAdditivePolynomial S B).rootSet K, x ≠ 0 ∧ u = algebraMap K _ (S+x^2) := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u - i S) (by decide : 0 < 2)
  have hu' : u = i S + z^2 := by rw [hz, add_sub_cancel]
  have hz0 : z ≠ 0 := by
    intro hzero
    have h0 : (i B)^2 = 0 := by
      rw [hu', hzero] at hu
      dsimp [i] at hu ⊢
      linear_combination hu
    exact pow_ne_zero 2 ((map_ne_zero_iff i i.injective).mpr hB) h0
  have hroot : ((boundaryAdditivePolynomial S B).map i).IsRoot z := by
    rw [IsRoot, boundaryAdditivePolynomial_map, boundaryAdditivePolynomial_eval,
      boundary_additive_root_iff_boundary_quartic_root hz0, ← hu']
    exact hu
  obtain ⟨x, rfl⟩ := hsplit.mem_range_of_isRoot
    (boundaryAdditivePolynomial_monic S B).ne_zero hroot
  refine ⟨x, ?_, (map_ne_zero_iff i i.injective).mp hz0, ?_⟩
  · rw [mem_rootSet_of_ne (boundaryAdditivePolynomial_monic S B).ne_zero,
      ← eval_map_algebraMap]
    rw [IsRoot, eval_map_apply, map_eq_zero_iff i i.injective] at hroot
    simpa using hroot
  · rw [map_add, map_pow]
    exact hu'

include hB hsplit in
theorem quartic_iff (u : K) :
    u^4 - S*u^3 + B^2 = 0 ↔
      ∃ x ∈ (boundaryAdditivePolynomial S B).rootSet K, x ≠ 0 ∧ u = S+x^2 := by
  constructor
  · intro hu
    let i := algebraMap K (AlgebraicClosure K)
    obtain ⟨x, hx, hx0, he⟩ := lift S B hB hsplit (i u)
      (by simpa only [i, map_add, map_sub, map_mul, map_pow, map_zero] using congrArg i hu)
    exact ⟨x, hx, hx0, i.injective he⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact (additive_mem_iff S B x hx0).mp hx

include hB hsplit in
theorem mem_quartic_iff (u : K) :
    u ∈ (boundaryQuartic S B).rootSet K ↔
      ∃ x ∈ (boundaryAdditivePolynomial S B).rootSet K, x ≠ 0 ∧ u = S+x^2 := by
  have hne : boundaryQuartic S B ≠ 0 := (integralBoundaryQuartic_monic S B).ne_zero
  rw [← quartic_iff S B hB hsplit, mem_rootSet_of_ne hne]
  simp [boundaryQuartic]

include hB hsplit in
/-- The projective image of the nonzero roots is exactly the quartic root set. -/
theorem quartic_image :
    (fun x : K => S+x^2) '' ((boundaryAdditivePolynomial S B).rootSet K \ {0}) =
      (boundaryQuartic S B).rootSet K := by
  ext u
  rw [mem_quartic_iff S B hB hsplit]
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Ne]
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, he⟩
    exact ⟨x, hx, hx0, he.symm⟩
  · rintro ⟨x, hx, hx0, he⟩
    exact ⟨x, ⟨hx, hx0⟩, he.symm⟩

include hB hsplit in
theorem quartic_splits : (boundaryQuartic S B).Splits := by
  let i := algebraMap K (AlgebraicClosure K)
  apply Splits.of_splits_map i (IsAlgClosed.splits _)
  intro u hu
  have hroot := (mem_roots (map_ne_zero
    (show boundaryQuartic S B ≠ 0 from (integralBoundaryQuartic_monic S B).ne_zero))).mp hu
  obtain ⟨x, _, _, he⟩ := lift S B hB hsplit u
    (by simpa [i, IsRoot, boundaryQuartic] using hroot)
  exact ⟨S+x^2, he.symm⟩

include hB hsplit in
theorem quartic_card : Nat.card ((boundaryQuartic S B).rootSet K) = 4 := by
  have hs : ((boundaryQuartic S B).map (algebraMap K K)).Splits := by
    simpa using quartic_splits S B hB hsplit
  rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (quartic_separable S B hB) hs,
    quartic_natDegree]

end GL3LLC.BoundaryOcticLines
