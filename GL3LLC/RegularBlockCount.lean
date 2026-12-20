import GL3LLC.RegularClasses
import GL3LLC.RegularCharacterSum

/-!
# Counting regular irreducible blocks

The trace of the selected character projectors in the regular
representation can be computed from its values on the subgroup or
by irreducible constituents. Comparing the two traces gives a
sum of squares and hence a count when the dimensions are equal.
-/

namespace GL3LLC.FiniteIrreducible

open CompactLineCriterion
open scoped Classical

variable {G : Type} [Group G]
  (H : Subgroup G) [H.Normal] (S : Set (H →* ℂˣ))
  (hs : ∀ χ ∈ S, ∀ g : G, ∃ χ' ∈ S, ∀ k : H, χ' k = χ (conjK H g k))

include hs in
private theorem block_trace [Fintype H] [Fintype S] (c : Class G) :
    (∑ χ : S, ∑ h : H, (χ.val h : ℂ)⁻¹ * ((c.dim : ℂ) * c.character h.val)) =
      (if Regular H S c then (c.dim : ℂ)^2 else 0) * (Nat.card H : ℂ) := by
  obtain ⟨A,rfl⟩ := Irrep.cls_surjective c
  calc
    _ = (A.cls.dim : ℂ) * (∑ χ : S, ∑ h : H, (χ.val h : ℂ)⁻¹ *
        LinearMap.trace ℂ A.space (A.rep h.val)) := by
      simp only [Finset.mul_sum, Irrep.character_cls]
      refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun h _ => ?_
      rw [mul_left_comm]
    _ = _ := by
      rw [projector_trace A.rep A.irr H S hs, regular_cls_iff, Irrep.dim_cls]
      split <;> ring

variable [Finite G] [Finite S]

omit [H.Normal] in
private theorem regular_trace [Fintype (Class G)] [Fintype H] (χ : H →* ℂˣ) :
    (∑ h : H, ∑ c : Class G,
      (χ h : ℂ)⁻¹ * ((c.dim : ℂ) * c.character h.val)) = (Nat.card G : ℂ) := by
  simp only [← Finset.mul_sum, regular_sum]
  rw [Finset.sum_eq_single_of_mem (1 : H) (Finset.mem_univ _)]
  · simp
  · intro h _ hne
    have he : h.val ≠ 1 := fun h0 => hne (Subtype.ext h0)
    simp [he]

include hs

/-- The selected subspace of the regular representation is a sum of
full blocks, with dimensions equal to the squares of their simple dimensions. -/
theorem regular_sum_squares [Fintype (Class G)] :
    (∑ c : {c : Class G // Regular H S c}, c.val.dim ^ 2) * Nat.card H =
      Nat.card S * Nat.card G := by
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite S
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul]
  simp only [Nat.cast_pow]
  rw [← Finset.sum_subtype (Finset.univ.filter (Regular H S)) (by simp)
    (fun c : Class G => (c.dim : ℂ)^2), Finset.sum_filter, Finset.sum_mul]
  simp only [← block_trace H S hs]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : S, (Nat.card G : ℂ) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_comm]
      exact regular_trace H χ.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := S)]

/-- Common dimension converts the sum of squares into an exact count. -/
theorem regular_block_count (d : ℕ) (hd : ∀ c, Regular H S c → c.dim = d) :
    Nat.card {c : Class G // Regular H S c} * d^2 * Nat.card H =
      Nat.card S * Nat.card G := by
  letI := Fintype.ofFinite (Class G)
  have h := regular_sum_squares H S hs
  have he (c : {c : Class G // Regular H S c}) : c.val.dim = d := hd _ c.property
  simpa only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card] using h

end GL3LLC.FiniteIrreducible
