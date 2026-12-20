import GL3LLC.BoundaryProjectiveRootBridge
import Mathlib.Tactic

namespace GL3LLC.BoundaryTameDescent

noncomputable section

/-- The pairing on leading roots used in the tame splitting argument. -/
def boundaryRootPairing
    {K : Type*} [Field K] (A c d : K) : K :=
  (c ^ 3 * d - c * d ^ 3) / A

theorem boundaryRootPairing_self
    {K : Type*} [Field K] (A c : K) :
    boundaryRootPairing A c c = 0 := by
  unfold boundaryRootPairing
  ring

theorem boundaryRootPairing_swap
    {K : Type*} [Field K] (A c d : K) :
    boundaryRootPairing A d c = -boundaryRootPairing A c d := by
  unfold boundaryRootPairing
  ring

theorem boundaryRootPairing_add_left
    {K : Type*} [Field K] [CharP K 3]
    (A c₁ c₂ d : K) :
    boundaryRootPairing A (c₁ + c₂) d =
      boundaryRootPairing A c₁ d + boundaryRootPairing A c₂ d := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hpow3 : (c₁ + c₂) ^ 3 = c₁ ^ 3 + c₂ ^ 3 := by
    calc
      (c₁ + c₂) ^ 3 =
          c₁ ^ 3 + 3 * c₁ ^ 2 * c₂ + 3 * c₁ * c₂ ^ 2 + c₂ ^ 3 := by ring
      _ = c₁ ^ 3 + c₂ ^ 3 := by rw [h3]; ring
  unfold boundaryRootPairing
  rw [hpow3]
  ring

theorem boundaryRootPairing_add_right
    {K : Type*} [Field K] [CharP K 3]
    (A c d₁ d₂ : K) :
    boundaryRootPairing A c (d₁ + d₂) =
      boundaryRootPairing A c d₁ + boundaryRootPairing A c d₂ := by
  rw [boundaryRootPairing_swap A (d₁ + d₂) c,
    boundaryRootPairing_add_left A d₁ d₂ c,
    boundaryRootPairing_swap A c d₁,
    boundaryRootPairing_swap A c d₂]
  ring

/-- For two leading roots, the pairing satisfies z^3=z, hence lies in the
prime-field copy of F_3 inside any characteristic-three residue field. -/
theorem boundaryRootPairing_cube_eq_self
    {K : Type*} [Field K] [CharP K 3]
    {s A c d : K} (hA : A ≠ 0)
    (hc : boundaryAdditiveEquation s A c = 0)
    (hd : boundaryAdditiveEquation s A d = 0) :
    (boundaryRootPairing A c d) ^ 3 = boundaryRootPairing A c d := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hsub3 (u v : K) : (u - v) ^ 3 = u ^ 3 - v ^ 3 := by
    calc
      (u - v) ^ 3 = u ^ 3 - 3 * u ^ 2 * v + 3 * u * v ^ 2 - v ^ 3 := by ring
      _ = u ^ 3 - v ^ 3 := by rw [h3]; ring
  have hc9 : c ^ 9 = -(s ^ 3 * c ^ 3 + A ^ 2 * c) := by
    unfold boundaryAdditiveEquation at hc
    linear_combination hc
  have hd9 : d ^ 9 = -(s ^ 3 * d ^ 3 + A ^ 2 * d) := by
    unfold boundaryAdditiveEquation at hd
    linear_combination hd
  unfold boundaryRootPairing
  calc
    ((c ^ 3 * d - c * d ^ 3) / A) ^ 3 =
        ((c ^ 3 * d) ^ 3 - (c * d ^ 3) ^ 3) / A ^ 3 := by
          rw [div_pow, hsub3]
    _ = (c ^ 9 * d ^ 3 - c ^ 3 * d ^ 9) / A ^ 3 := by ring
    _ = (A ^ 2 * (c ^ 3 * d - c * d ^ 3)) / A ^ 3 := by
          rw [hc9, hd9]
          ring
    _ = (c ^ 3 * d - c * d ^ 3) / A := by
          field_simp [hA]

theorem boundaryRootPairing_zero_iff_same_line
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A)
    (hA : A ≠ 0) {x y : TwistPlane} (hx : x ≠ 0) (hy : y ≠ 0) :
    boundaryRootPairing A (P.root x) (P.root y) = 0 ↔
      x = y ∨ x = -y := by
  have hcx : P.root x ≠ 0 := by
    intro hzero
    apply hx
    apply P.root_injective
    simpa [P.root_zero] using hzero
  have hcy : P.root y ≠ 0 := by
    intro hzero
    apply hy
    apply P.root_injective
    simpa [P.root_zero] using hzero
  constructor
  · intro h
    have hnum :
        P.root x ^ 3 * P.root y - P.root x * P.root y ^ 3 = 0 := by
      simpa [boundaryRootPairing, hA] using h
    have hfac :
        (P.root x * P.root y) *
          (P.root x ^ 2 - P.root y ^ 2) = 0 := by
      calc
        (P.root x * P.root y) *
            (P.root x ^ 2 - P.root y ^ 2) =
          P.root x ^ 3 * P.root y - P.root x * P.root y ^ 3 := by ring
        _ = 0 := hnum
    have hsq : P.root x ^ 2 = P.root y ^ 2 := by
      rcases mul_eq_zero.mp hfac with hxy | hsq
      · rcases mul_eq_zero.mp hxy with hx0 | hy0
        · exact False.elim (hcx hx0)
        · exact False.elim (hcy hy0)
      · exact sub_eq_zero.mp hsq
    apply (projectiveQuarticCoordinate_eq_iff P x y).mp
    unfold projectiveQuarticCoordinate
    rw [hsq]
  · intro h
    rcases h with rfl | hxy
    · exact boundaryRootPairing_self _ _
    · unfold boundaryRootPairing
      rw [hxy, P.root_neg]
      ring

theorem exists_vector_off_projective_line :
    ∀ x : TwistPlane, x ≠ 0 →
      ∃ y : TwistPlane, y ≠ 0 ∧ ¬(x = y ∨ x = -y) := by
  intro x _
  by_cases hx : x 0 = 0
  · refine ⟨projectiveRep0, ?_, ?_⟩
    · intro he
      simpa [projectiveRep0] using congrFun he 0
    · rintro (he | he) <;> simpa [hx, projectiveRep0] using congrFun he 0
  · refine ⟨projectiveRep1, ?_, ?_⟩
    · intro he
      simpa [projectiveRep1] using congrFun he 1
    · rintro (he | he) <;> apply hx <;> simpa [projectiveRep1] using congrFun he 0

/-- Nondegeneracy of the manuscript pairing on the two-dimensional root plane. -/
theorem boundaryRootPairing_nondegenerate
    {K : Type*} [Field K] [CharP K 3]
    {s A : K} (P : BoundaryLeadingRootPlane K s A) (hA : A ≠ 0) :
    ∀ x : TwistPlane,
      (∀ y : TwistPlane,
        boundaryRootPairing A (P.root x) (P.root y) = 0) → x = 0 := by
  intro x hall
  by_contra hx
  obtain ⟨y, hy, hnot⟩ := exists_vector_off_projective_line x hx
  have hzero := hall y
  exact hnot ((boundaryRootPairing_zero_iff_same_line P hA hx hy).mp hzero)

end

end GL3LLC.BoundaryTameDescent
