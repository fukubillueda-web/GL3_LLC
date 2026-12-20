import GL3LLC.CompactInducedLine

/-!
# Extending a character across a normalizing subgroup

If the image of `e` normalizes `H`, their product is a subgroup. A
character of `H` invariant under this image and a character of the
source agreeing on the preimage of `H` define a unique character of the
product. Neither injectivity of `e` nor commutativity of the groups is
required.
-/

namespace GL3LLC.TorusProduct

variable {T G : Type} [Group T] [Group G] (e : T →* G) (H : Subgroup G)
  (hne : ∀ t : T, ∀ g ∈ H, e t * g * (e t)⁻¹ ∈ H)

/-- The subgroup of products `e t * k` with `k ∈ H`. -/
def prod : Subgroup G where
  carrier := {g | ∃ (t : T) (k : G), k ∈ H ∧ g = e t * k}
  one_mem' := ⟨1, 1, H.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, h, hh, rfl⟩ ⟨t, k, hk, rfl⟩
    refine ⟨s * t, _, H.mul_mem (hne t⁻¹ _ hh) hk, ?_⟩
    simp only [map_mul, map_inv, inv_inv, mul_assoc, mul_inv_cancel_left]
  inv_mem' := by
    rintro _ ⟨t, k, hk, rfl⟩
    refine ⟨t⁻¹, _, hne t _ (H.inv_mem hk), ?_⟩
    rw [mul_inv_rev, map_inv, mul_assoc (e t), inv_mul_cancel_left]

theorem mem_prod (t : T) : e t ∈ prod e H hne :=
  ⟨t, 1, H.one_mem, (mul_one _).symm⟩

theorem le_prod : H ≤ prod e H hne := by
  intro g hg
  exact ⟨1, g, hg, by simp⟩

variable (φ : H →* ℂˣ) (η : T →* ℂˣ)

/-- Agreement on the intersection makes the product of character values
independent of the chosen factorization. -/
private theorem well_defined
    (hagree : ∀ t (ht : e t ∈ H), η t = φ ⟨e t, ht⟩)
    (s t : T) (h k : H) (heq : e s * h.val = e t * k.val) :
    η s * φ h = η t * φ k := by
  have he : e (s⁻¹ * t) = (h * k⁻¹).val := by
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul,
      ← mul_assoc, heq, mul_inv_cancel_right]
  have ha : η (s⁻¹ * t) = φ (h * k⁻¹) := by
    rw [hagree _ (he.symm ▸ (h * k⁻¹).property)]
    exact congrArg φ (Subtype.ext he)
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at ha
  exact ha.symm

/-- Compatible characters extend uniquely to the product. -/
theorem exists_unique
    (hinv : ∀ t (k : H), φ ⟨e t * k.val * (e t)⁻¹, hne t _ k.property⟩ = φ k)
    (hagree : ∀ t (ht : e t ∈ H), η t = φ ⟨e t, ht⟩) :
    ∃! χ : prod e H hne →* ℂˣ,
      (∀ t, χ ⟨e t, mem_prod e H hne t⟩ = η t) ∧
      ∀ k : H, χ ⟨k.val, le_prod e H hne k.property⟩ = φ k := by
  have factor (g : prod e H hne) : ∃ t : T, ∃ k : H, g.val = e t * k.val := by
    obtain ⟨t, k, hk, he⟩ := g.property
    exact ⟨t, ⟨k, hk⟩, he⟩
  choose s k hsk using factor
  let f (g : prod e H hne) := η (s g) * φ (k g)
  have hf (g : prod e H hne) (t : T) (h : H) (he : g.val = e t * h.val) :
      f g = η t * φ h :=
    well_defined e H φ η hagree _ _ _ _ ((hsk g).symm.trans he)
  let χ : prod e H hne →* ℂˣ :=
    { toFun := f
      map_one' := by simpa using hf 1 1 1 (by simp)
      map_mul' := by
        intro g u
        let a : H := ⟨_, hne (s u)⁻¹ _ (k g).property⟩
        have ha : φ a = φ (k g) := hinv _ _
        have hu : (g * u).val = e (s g * s u) * (a * k u).val := by
          rw [Subgroup.coe_mul, hsk g, hsk u]
          simp only [a, Subgroup.coe_mul, map_mul, map_inv, inv_inv, mul_assoc,
            mul_inv_cancel_left]
        rw [hf _ _ _ hu, map_mul, map_mul, ha]
        unfold f
        ac_rfl }
  refine ⟨χ, ⟨fun t => ?_, fun h => ?_⟩, ?_⟩
  · exact (hf _ t 1 (by simp)).trans (by simp)
  · exact (hf _ 1 h (by simp)).trans (by simp)
  · rintro χ' ⟨ht, hh⟩
    apply MonoidHom.ext
    intro g
    have he : g = (⟨e (s g), mem_prod e H hne (s g)⟩ : prod e H hne) *
        ⟨(k g).val, le_prod e H hne (k g).property⟩ := Subtype.ext (hsk g)
    change χ' g = η (s g) * φ (k g)
    exact (congrArg χ' he).trans (by rw [map_mul, ht, hh])

end GL3LLC.TorusProduct
