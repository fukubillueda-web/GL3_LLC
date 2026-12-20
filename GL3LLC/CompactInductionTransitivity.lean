import GL3LLC.CompactInducedLine

/-!
# Transitivity of compact induction from a line

For subgroups `I ≤ J ≤ G`, evaluation at the identity of `J` identifies
the two successive inductions with direct compact induction from `I`.
The inverse sends a scalar function `f` at `g` to the function `j ↦ f (j * g)`.
Both support bounds are proved on finite sets of coset representatives,
so this also applies without an index assumption on `I` in `J`.
-/

namespace GL3LLC.VectorInduction

open scoped Classical

noncomputable section

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section Induction

variable (J : Subgroup G) (Λ : Representation ℂ J V)

/-- Support in a finite union of right cosets of `J`. -/
def FiniteSupportMod (f : G → V) : Prop :=
  ∃ S : Finset G, ∀ g, f g ≠ 0 → ∃ j : J, ∃ s ∈ S, g = j.val * s

/-- Vector-valued compact induction for an open subgroup. -/
def space : Submodule ℂ (G → V) where
  carrier := {f | (∀ (j : J) (g : G), f (j.val * g) = Λ j (f g)) ∧ FiniteSupportMod J f}
  zero_mem' := ⟨by simp, ∅, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, S, hS⟩ ⟨hk, T, hT⟩
    refine ⟨?_, S ∪ T, ?_⟩
    · intro j g
      simp only [Pi.add_apply, hf, hk, map_add]
    · intro g hg
      by_cases h : f g = 0
      · obtain ⟨j, s, hs, he⟩ := hT g (by simpa [h] using hg)
        exact ⟨j, s, Finset.mem_union_right _ hs, he⟩
      · obtain ⟨j, s, hs, he⟩ := hS g h
        exact ⟨j, s, Finset.mem_union_left _ hs, he⟩
  smul_mem' := by
    rintro a f ⟨hf, S, hS⟩
    refine ⟨?_, S, ?_⟩
    · intro j g
      simp only [Pi.smul_apply, hf, map_smul]
    · intro g hg
      exact hS g fun h => hg (by simp [h])

theorem mem_space (f : G → V) :
    f ∈ space J Λ ↔ (∀ (j : J) (g : G), f (j.val * g) = Λ j (f g)) ∧
      FiniteSupportMod J f := Iff.rfl

private theorem translate_mem (g : G) (f : space J Λ) :
    (fun x => f.val (x * g)) ∈ space J Λ := by
  obtain ⟨hf, S, hS⟩ := f.property
  refine ⟨fun j x => ?_, S.image (fun s => s * g⁻¹), ?_⟩
  · simp only [mul_assoc, hf]
  · intro x hx
    obtain ⟨j, s, hs, he⟩ := hS (x * g) hx
    exact ⟨j, s * g⁻¹, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩

/-- The action by right translations. -/
def rep : Representation ℂ G (space J Λ) where
  toFun g :=
    { toFun := fun f => ⟨_, translate_mem J Λ g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' := fun g h => LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

@[simp]
theorem rep_apply (g : G) (f : space J Λ) (x : G) :
    (rep J Λ g f).val x = f.val (x * g) := rfl

/-- A realization of `ρ` as compact induction from `Λ`. -/
def IsInduced (ρ : Representation ℂ G W) : Prop :=
  ∃ e : W ≃ₗ[ℂ] space J Λ, ∀ g w, e (ρ g w) = rep J Λ g (e w)

end Induction

section Transitivity

variable (I J : Subgroup G) (hIJ : I ≤ J) (χ : I →* ℂˣ)
  (Λ : Representation ℂ J V)

local notation "K" => I.subgroupOf J
local notation "χJ" => MonoidHom.comp χ (MulEquiv.toMonoidHom (Subgroup.subgroupOfEquivOfLe hIJ))

/-- Restrict the translate of a scalar function to the intermediate subgroup. -/
private def slice (f : CompactInducedLine.space I χ) (g : G) :
    CompactInducedLine.space K χJ := by
  refine ⟨fun j => f.val (j.val * g), ?_, ?_⟩
  · intro i j
    change f.val (i.val.val * j.val * g) = (χ ⟨i.val.val, i.property⟩ : ℂ) * f.val (j.val * g)
    rw [mul_assoc]
    exact f.property.1 ⟨_, i.property⟩ _
  · obtain ⟨S, hS⟩ := f.property.2
    let t (s : G) : J := if h : s * g⁻¹ ∈ J then ⟨_, h⟩ else 1
    refine ⟨S.image t, fun j hj => ?_⟩
    obtain ⟨i, s, hs, he⟩ := hS (j.val * g) hj
    have hs' : s * g⁻¹ = i.val⁻¹ * j.val := by
      rw [show s = i.val⁻¹ * (j.val * g) by rw [he, inv_mul_cancel_left],
        mul_assoc, mul_inv_cancel_right]
    have hJ : s * g⁻¹ ∈ J := hs'.symm ▸ J.mul_mem (J.inv_mem (hIJ i.property)) j.property
    refine ⟨⟨⟨i.val, hIJ i.property⟩, i.property⟩, t s,
      Finset.mem_image.mpr ⟨s, hs, rfl⟩, Subtype.ext ?_⟩
    change j.val = i.val * (t s).val
    simp only [t, dif_pos hJ, hs', mul_inv_cancel_left]

variable (e : V ≃ₗ[ℂ] CompactInducedLine.space (I.subgroupOf J)
    (χ.comp (Subgroup.subgroupOfEquivOfLe hIJ).toMonoidHom))
  (he : ∀ j v, e (Λ j v) = CompactInducedLine.rep (I.subgroupOf J)
    (χ.comp (Subgroup.subgroupOfEquivOfLe hIJ).toMonoidHom) j (e v))

include he in
/-- On each of finitely many cosets of `J`, the value in the inducing
space contributes only finitely many cosets of `I`. -/
private theorem eval_mem (f : space J Λ) :
    (fun g => (e (f.val g)).val 1) ∈ CompactInducedLine.space I χ := by
  constructor
  · intro i g
    let k : K := ⟨⟨i.val, hIJ i.property⟩, i.property⟩
    change (e (f.val (k.val.val * g))).val 1 = _
    rw [f.property.1 k.val g, he, CompactInducedLine.rep_apply, one_mul]
    have h := (e (f.val g)).property.1 k 1
    rw [mul_one] at h
    exact h
  · obtain ⟨S, hS⟩ := f.property.2
    have hsupport (s : G) := (e (f.val s)).property.2
    unfold CompactInducedLine.FiniteSupportMod at hsupport
    choose T hT using hsupport
    refine ⟨S.biUnion (fun s => (T s).image (fun j => j.val * s)), fun g hg => ?_⟩
    change (e (f.val g)).val 1 ≠ 0 at hg
    have hne : f.val g ≠ 0 := by
      intro h
      apply hg
      rw [h, map_zero]
      rfl
    obtain ⟨j, s, hs, rfl⟩ := hS g hne
    rw [f.property.1, he, CompactInducedLine.rep_apply, one_mul] at hg
    obtain ⟨i, t, ht, heq⟩ := hT s j hg
    refine ⟨⟨i.val.val, i.property⟩, t.val * s,
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
    rw [heq]
    exact mul_assoc _ _ _

include he in
/-- Each nonzero slice lies above a right coset from the original finite support. -/
private theorem slice_mem (f : CompactInducedLine.space I χ) :
    (fun g => e.symm (slice I J hIJ χ f g)) ∈ space J Λ := by
  constructor
  · intro j g
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext t
    exact congrArg f.val (mul_assoc t.val j.val g).symm
  · obtain ⟨S, hS⟩ := f.property.2
    refine ⟨S, fun g hg => ?_⟩
    have hne : ∃ j : J, f.val (j.val * g) ≠ 0 := by
      by_contra! h
      have hz : slice I J hIJ χ f g = 0 := Subtype.ext (funext h)
      exact hg ((congrArg e.symm hz).trans (map_zero e.symm))
    obtain ⟨j, hj⟩ := hne
    obtain ⟨i, s, hs, heq⟩ := hS _ hj
    refine ⟨j⁻¹ * ⟨i.val, hIJ i.property⟩, s, hs, ?_⟩
    change g = j.val⁻¹ * i.val * s
    rw [mul_assoc, ← heq, inv_mul_cancel_left]

include he in
private def inductionEquiv : space J Λ ≃ₗ[ℂ] CompactInducedLine.space I χ where
  toFun f := ⟨_, eval_mem I J hIJ χ Λ e he f⟩
  invFun f := ⟨_, slice_mem I J hIJ χ Λ e he f⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext j
    change (e (f.val (j.val * g))).val 1 = (e (f.val g)).val j
    rw [f.property.1, he, CompactInducedLine.rep_apply, one_mul]
  right_inv f := by
    apply Subtype.ext
    funext g
    change (e (e.symm (slice I J hIJ χ f g))).val 1 = f.val g
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg f.val (one_mul g)
  map_add' f k := by
    apply Subtype.ext
    funext g
    change (e (f.val g + k.val g)).val 1 = _
    rw [map_add]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext g
    change (e (a • f.val g)).val 1 = _
    rw [map_smul]
    rfl

/-- Compact induction through an intermediate subgroup is transitive
when the initial representation is a character. -/
theorem transitivity (ρ : Representation ℂ G W)
    (hΛ : CompactInducedLine.IsInduced K χJ Λ) (hρ : IsInduced J Λ ρ) :
    CompactInducedLine.IsInduced I χ ρ := by
  obtain ⟨e, he⟩ := hΛ
  obtain ⟨d, hd⟩ := hρ
  refine ⟨d.trans (inductionEquiv I J hIJ χ Λ e he), fun g w => ?_⟩
  rw [LinearEquiv.trans_apply, hd]
  rfl

end Transitivity

end

end GL3LLC.VectorInduction
