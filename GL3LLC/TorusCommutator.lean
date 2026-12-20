import GL3LLC.TorusProduct

/-!
# Commutators in a product with an abelian normalizing group

The two orders of multiplication have the same torus component. Moving
the subgroup factors to the left by conjugation preserves their character
values, so the commutator belongs to the kernel of that character.
-/

namespace GL3LLC.TorusProduct

variable {T G : Type} [CommGroup T] [Group G] (e : T →* G) (H : Subgroup G)
  (hne : ∀ t : T, ∀ g ∈ H, e t * g * (e t)⁻¹ ∈ H)
  (φ : H →* ℂˣ)
  (hinv : ∀ t (k : H), φ ⟨e t * k.val * (e t)⁻¹, hne t _ k.property⟩ = φ k)

include hinv

private theorem product_factor (s t : T) (h k : H) :
    ∃ u : H, (e s * h.val) * (e t * k.val) = u.val * e (s * t) ∧
      φ u = φ h * φ k := by
  let x : H := ⟨_, hne s _ h.property⟩
  let y : H := ⟨_, hne (s * t) _ k.property⟩
  refine ⟨x * y, ?_, (map_mul φ x y).trans (congrArg₂ (· * ·) (hinv s h) (hinv (s * t) k))⟩
  simp only [x, y, Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [map_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Any two elements of the product commute modulo the character kernel. -/
theorem commutator (a : G) (ha : a ∈ prod e H hne) (b : G) (hb : b ∈ prod e H hne) :
    ∃ k : H, a * b = k.val * (b * a) ∧ φ k = 1 := by
  obtain ⟨s, x, hx, rfl⟩ := ha
  obtain ⟨t, y, hy, rfl⟩ := hb
  obtain ⟨u, hu, hφu⟩ := product_factor e H hne φ hinv s t ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨v, hv, hφv⟩ := product_factor e H hne φ hinv t s ⟨y, hy⟩ ⟨x, hx⟩
  refine ⟨u * v⁻¹, ?_, ?_⟩
  · rw [hu, hv, mul_comm t s, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
      inv_mul_cancel_left]
  · rw [map_mul, map_inv, hφu, hφv, mul_comm (φ ⟨y, hy⟩), mul_inv_cancel]

/-- The same assertion in an ambient subgroup containing the product. -/
theorem commutator_subgroupOf (J : Subgroup G) (hIJ : prod e H hne ≤ J)
    (a : J) (ha : a ∈ (prod e H hne).subgroupOf J)
    (b : J) (hb : b ∈ (prod e H hne).subgroupOf J) :
    let hHJ := (le_prod e H hne).trans hIJ
    ∃ k : H.subgroupOf J, a * b = k.val * (b * a) ∧
      (φ.comp (Subgroup.subgroupOfEquivOfLe hHJ).toMonoidHom) k = 1 := by
  intro hHJ
  obtain ⟨k, hk, hφ⟩ := commutator e H hne φ hinv a.val ha b.val hb
  exact ⟨⟨⟨k.val, hHJ k.property⟩, k.property⟩, Subtype.ext hk, hφ⟩

end GL3LLC.TorusProduct
