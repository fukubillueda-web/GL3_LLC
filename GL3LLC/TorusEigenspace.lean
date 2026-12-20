import GL3LLC.ClassicalTypeSpace
import GL3LLC.TorusProduct

/-!
# Extending an occurring weight across a commutative group

The normalizing group preserves the weight space. Its commuting operators
have a common eigenvector there, even when the ambient representation is
infinite-dimensional. The character on this line agrees with the original
character on the intersection.
-/

namespace GL3LLC.TorusProduct

open CompactLineCriterion ClassicalIntertwining

variable {T G V : Type} [CommGroup T] [Group G] [AddCommGroup V] [Module ℂ V]

/-- On a minimal nonzero invariant subspace, every eigenspace of a member
of the commuting family is either zero or the entire subspace. -/
theorem common_eigenvector {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] {ι : Type}
    (A : ι → Module.End ℂ W) (hcomm : ∀ i j v, A i (A j v) = A j (A i v)) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, A i v = c • v := by
  let S : Set (Submodule ℂ W) := {M | M ≠ ⊥ ∧ ∀ i, ∀ x ∈ M, A i x ∈ M}
  have htop : (⊤ : Submodule ℂ W) ∈ S := ⟨top_ne_bot, fun _ _ _ => trivial⟩
  obtain ⟨M, ⟨hM, hstable⟩, hmin⟩ := wellFounded_lt.has_min S ⟨⊤, htop⟩
  letI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  refine ⟨v, hv0, ?_⟩
  intro i
  let B : Module.End ℂ M := (A i).restrict (hstable i)
  obtain ⟨c, hc⟩ := B.exists_eigenvalue
  let N := M ⊓ (A i).eigenspace c
  have hN : N ∈ S := by
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    have he : A i w.val = c • w.val := congrArg Subtype.val hw.apply_eq_smul
    have hn : N ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨w.val, ⟨w.property, Module.End.mem_eigenspace_iff.mpr he⟩, fun h => hw.2 (Subtype.ext h)⟩
    refine ⟨hn, ?_⟩
    rintro j x ⟨hx, hx'⟩
    refine ⟨hstable j x hx, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [hcomm, Module.End.mem_eigenspace_iff.mp hx', map_smul]
  have he : N = M := eq_of_le_of_not_lt inf_le_left (hmin N hN)
  have hvN : v ∈ N := he.symm ▸ hv
  exact ⟨c, Module.End.mem_eigenspace_iff.mp hvN.2⟩

variable (e : T →* G) (H : Subgroup G)
  (hne : ∀ t : T, ∀ g ∈ H, e t * g * (e t)⁻¹ ∈ H) (f : H →* ℂˣ)

/-- An invariant occurring character with finite-dimensional weight space
extends to an occurring character of the product. -/
theorem exists_occurring
    (hinv : ∀ t (k : H), f ⟨e t * k.val * (e t)⁻¹, hne t _ k.property⟩ = f k)
    (ρ : Representation ℂ G V) (h : Occurs ρ H f)
    (hfd : FiniteDimensional ℂ (weightSpace ρ H f)) :
    ∃ χ : prod e H hne →* ℂˣ,
      (∀ k : H, χ ⟨k.val, le_prod e H hne k.property⟩ = f k) ∧
      Occurs ρ (prod e H hne) χ := by
  let W := weightSpace ρ H f
  letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff W).mpr
    (by obtain ⟨x, hx, he⟩ := h; exact ⟨x, he, hx⟩))
  have hstable (t : T) (x : V) (hx : x ∈ W) : ρ (e t) x ∈ W := by
    intro k
    let u : H := ⟨_, hne t⁻¹ _ k.property⟩
    have hu : f u = f k := hinv t⁻¹ k
    have he : e t * u.val = k.val * e t := by
      simp [u, mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply,
      hx u, hu, map_smul]
  let A : T → Module.End ℂ W := fun t => (ρ (e t)).restrict (hstable t)
  have hcomm (s t : T) (v : W) : A s (A t v) = A t (A s v) := by
    apply Subtype.ext
    change ρ (e s) (ρ (e t) v.val) = ρ (e t) (ρ (e s) v.val)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, mul_comm s t]
  obtain ⟨w, hw, heig⟩ := common_eigenvector A hcomm
  have hw0 : w.val ≠ 0 := fun he => hw (Subtype.ext he)
  choose c hc using heig
  have hc' (t : T) : ρ (e t) w.val = c t • w.val := congrArg Subtype.val (hc t)
  let η : T →* ℂˣ := MonoidHom.toHomUnits
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hw0
        change c 1 • w.val = (1 : ℂ) • w.val
        rw [← hc', map_one, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro s t
        apply smul_left_injective ℂ hw0
        change c (s*t) • w.val = (c s * c t) • w.val
        rw [← hc', map_mul, map_mul, Module.End.mul_apply, hc', map_smul, hc',
          mul_smul, smul_comm (c t) (c s)] }
  have hagree (t : T) (ht : e t ∈ H) : η t = f ⟨e t, ht⟩ := by
    apply Units.ext
    apply smul_left_injective ℂ hw0
    exact (hc' t).symm.trans (w.property ⟨e t, ht⟩)
  obtain ⟨χ, ⟨ht, hk⟩, _⟩ := exists_unique e H hne f η hinv hagree
  refine ⟨χ, hk, w.val, hw0, ?_⟩
  intro g
  obtain ⟨t, k, hkH, he⟩ := g.property
  have he' : g = (⟨e t, mem_prod e H hne t⟩ : prod e H hne) *
      ⟨k, le_prod e H hne hkH⟩ := Subtype.ext he
  have hχ : χ g = η t * f ⟨k, hkH⟩ := by rw [he', map_mul, ht, hk ⟨k, hkH⟩]
  have hwk : ρ k w.val = (f ⟨k, hkH⟩ : ℂ) • w.val := w.property ⟨k, hkH⟩
  rw [he, map_mul, Module.End.mul_apply, hwk, map_smul, hc', hχ, Units.val_mul, mul_smul,
    smul_comm]
  rfl

end GL3LLC.TorusProduct
