import GL3LLC.CompactInducedLine

/-!
# A character in a finite Heisenberg representation

After cancelling the prescribed character, the plane has at most q
distinct operators. Conjugation supplies q distinct weights on them.
Character independence makes these weights a basis of functions on the
image. Averaging cannot vanish, since conjugating such a vanishing sum
would give a vanishing sum against every weight, including the indicator
of the identity.
-/

namespace GL3LLC.PlaneEigenvector

noncomputable section
open scoped Classical

variable {K V ι : Type} [Group K] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  [Fintype ι] (σ : Representation ℂ K V) (r : ι → K →* ℂ)
  (T : ι → V ≃ₗ[ℂ] V)
  (ht : ∀ (i : ι) (k : K) (v : V), T i (σ k v) = r i k • σ k (T i v))
  (hinj : Function.Injective r)
  (hbound : ∃ t : ι → K, ∀ k : K, ∃ j : ι, σ k = σ (t j))

omit [Nontrivial V] in
private def perm (k : K) : Set.range σ ≃ Set.range σ where
  toFun y := ⟨σ k * y.val, by obtain ⟨a, ha⟩ := y.property; exact ⟨k*a, by rw [map_mul, ha]⟩⟩
  invFun y := ⟨σ k⁻¹ * y.val, by obtain ⟨a, ha⟩ := y.property; exact ⟨k⁻¹*a, by rw [map_mul, ha]⟩⟩
  left_inv y := Subtype.ext (by dsimp; rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])
  right_inv y := Subtype.ext (by dsimp; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul])

omit [Fintype ι] in
include ht in
private theorem weight_eq (i : ι) (k l : K) (h : σ k = σ l) : r i k = r i l := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  let v := (T i).symm (σ l⁻¹ w)
  have he : σ l (T i v) = w := by
    unfold v
    rw [LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have h1 := ht i k v
  rw [h, ht, he] at h1
  exact smul_left_injective ℂ hw h1.symm

include ht hinj hbound in
theorem exists_fixed : ∃ v : V, v ≠ 0 ∧ ∀ k : K, σ k v = v := by
  obtain ⟨t, hcov⟩ := hbound
  let Y := Set.range σ
  let f : K → Y := fun k => ⟨σ k, k, rfl⟩
  have hsurj : Function.Surjective (f ∘ t) := by
    rintro ⟨_, k, rfl⟩
    obtain ⟨j, he⟩ := hcov k
    exact ⟨j, Subtype.ext he.symm⟩
  letI : Fintype Y := Fintype.ofSurjective (f ∘ t) hsurj
  letI : Nonempty ι := ⟨(hcov 1).choose⟩
  let w : ι → Y → ℂ := fun i y => r i y.property.choose
  have hw (i : ι) (k : K) : w i (f k) = r i k :=
    weight_eq σ r T ht i _ k (f k).property.choose_spec
  have hli : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ f)
    have he : (LinearMap.funLeft ℂ ℂ f) ∘ w = fun i k => r i k := by
      funext i k
      exact hw i k
    rw [he]
    exact (linearIndependent_monoidHom K ℂ).comp r hinj
  have hspan : Submodule.span ℂ (Set.range w) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    apply le_antisymm hli.fintype_card_le_finrank
    rw [Module.finrank_pi]
    exact Fintype.card_le_of_surjective _ hsurj
  have hnonzero : ∃ v : V, (∑ y : Y, y.val v) ≠ 0 := by
    by_contra! hvan
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hwvan (i : ι) : (∑ y : Y, w i y • y.val v) = 0 := by
      have h := congrArg (T i) (hvan ((T i).symm v))
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      rintro ⟨_, k, rfl⟩ _
      change w i (f k) • σ k v = T i (σ k ((T i).symm v))
      rw [hw, ht, LinearEquiv.apply_symm_apply]
    let g : Y → ℂ := fun y => if y = f 1 then 1 else 0
    have hg : g ∈ Submodule.span ℂ (Set.range w) := by rw [hspan]; trivial
    have hz : (∑ y : Y, g y • y.val v) = 0 := by
      clear_value g
      induction hg using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hwvan i
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul a x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx, smul_zero]
    apply hv
    simpa [g, ite_smul, f] using hz
  obtain ⟨v, hv⟩ := hnonzero
  refine ⟨_, hv, fun k => ?_⟩
  rw [map_sum]
  exact Equiv.sum_comp (perm σ k) (fun y : Y => y.val v)

end
end GL3LLC.PlaneEigenvector
