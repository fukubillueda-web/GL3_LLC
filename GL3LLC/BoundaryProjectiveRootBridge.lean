import GL3LLC.BoundaryQuarticBridge
import GL3LLC.BoundaryConstruction
import Mathlib.Tactic

namespace GL3LLC.BoundaryTameDescent

open GL3LLC.BoundaryConstruction

noncomputable section

/-- Four canonical representatives for the four lines in `F_3^2`. -/
def projectiveRep0 : TwistPlane := fun i => if i = 0 then 1 else 0

def projectiveRep1 : TwistPlane := fun i => if i = 0 then 0 else 1

def projectiveRepPlus : TwistPlane := fun _ => 1

def projectiveRepMinus : TwistPlane := fun i => if i = 0 then 1 else -1

def projectiveReps : Finset TwistPlane :=
  {projectiveRep0, projectiveRep1, projectiveRepPlus, projectiveRepMinus}

theorem projectiveReps_card : projectiveReps.card = 4 := by
  native_decide

theorem projectiveReps_nonzero :
    ∀ x : TwistPlane, x ∈ projectiveReps → x ≠ 0 := by
  native_decide

theorem exists_projective_rep :
    ∀ x : TwistPlane, x ≠ 0 →
      ∃ r ∈ projectiveReps, x = r ∨ x = -r := by
  native_decide

theorem projectiveReps_sign_unique :
    ∀ {x y : TwistPlane}, x ∈ projectiveReps → y ∈ projectiveReps →
      (x = y ∨ x = -y) → x = y := by
  native_decide

theorem BoundaryLeadingRootPlane.root_neg
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) (x : TwistPlane) :
    P.root (-x) = -P.root x := by
  have hzero : P.root (-x) + P.root x = 0 := by
    calc
      P.root (-x) + P.root x = P.root ((-x) + x) := (P.root_add (-x) x).symm
      _ = 0 := by simp [P.root_zero]
  linear_combination hzero

/-- The projective coordinate occurring in the boundary quartic. -/
def projectiveQuarticCoordinate
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) (x : TwistPlane) : K :=
  s + (P.root x) ^ 2

theorem projectiveQuarticCoordinate_eq_iff
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A)
    (x y : TwistPlane) :
    projectiveQuarticCoordinate P x = projectiveQuarticCoordinate P y ↔
      x = y ∨ x = -y := by
  constructor
  · intro h
    have hsq : (P.root x) ^ 2 = (P.root y) ^ 2 := by
      unfold projectiveQuarticCoordinate at h
      linear_combination h
    have hmul :
        (P.root x - P.root y) * (P.root x + P.root y) = 0 := by
      calc
        (P.root x - P.root y) * (P.root x + P.root y) =
            (P.root x) ^ 2 - (P.root y) ^ 2 := by ring
        _ = 0 := by rw [hsq]; ring
    rcases mul_eq_zero.mp hmul with hxy | hxy
    · left
      apply P.root_injective
      exact sub_eq_zero.mp hxy
    · right
      apply P.root_injective
      rw [P.root_neg]
      linear_combination hxy
  · intro h
    rcases h with rfl | hxy
    · rfl
    · unfold projectiveQuarticCoordinate
      rw [hxy, P.root_neg]
      ring

noncomputable def projectiveQuarticImage
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) : Finset K := by
  classical
  exact projectiveReps.image (projectiveQuarticCoordinate P)

theorem projectiveQuarticImage_card
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) :
    (projectiveQuarticImage P).card = 4 := by
  classical
  change (projectiveReps.image (projectiveQuarticCoordinate P)).card = 4
  rw [Finset.card_image_iff.mpr (by
    intro x hx y hy hxy
    exact projectiveReps_sign_unique hx hy
      ((projectiveQuarticCoordinate_eq_iff P x y).mp hxy))]
  exact projectiveReps_card

theorem projectiveQuarticImage_is_root
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A)
    {y : K} (hy : y ∈ projectiveQuarticImage P) :
    (boundaryQuartic s A).eval y = 0 := by
  classical
  unfold projectiveQuarticImage at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hx0 : x ≠ 0 := projectiveReps_nonzero x hx
  have hroot0 : P.root x ≠ 0 := by
    intro hzero
    apply hx0
    apply P.root_injective
    simpa [P.root_zero] using hzero
  have hquartic := boundary_quartic_of_nonzero_additive_root
    hroot0 (P.root_equation x)
  simpa [projectiveQuarticCoordinate, boundaryQuartic] using hquartic

end

end GL3LLC.BoundaryTameDescent
