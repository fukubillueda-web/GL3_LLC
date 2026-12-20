import GL3LLC.CompactInductionTransitivity

/-!
# Vector-valued compact induction through an intermediate subgroup

A translate restricted to the intermediate subgroup defines a vector
for the first induction. Evaluation at the identity reverses this operation.
At finite relative index, a choice of representatives for the right cosets
gives coordinates in the inducing space.
-/

namespace GL3LLC.VectorInduction

open scoped Classical

noncomputable section

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section Transitivity

variable (I J : Subgroup G) (hIJ : I ≤ J) (Λ : Representation ℂ I V)

local notation "K" => I.subgroupOf J
local notation "ΛJ" => MonoidHom.comp Λ (MulEquiv.toMonoidHom (Subgroup.subgroupOfEquivOfLe hIJ))

/-- The space compactly induced from `I` to `J`. -/
abbrev intermediateSpace := space K ΛJ

/-- The intermediate representation of `J`. -/
def intermediate : Representation ℂ J (intermediateSpace I J hIJ Λ) := rep K ΛJ

@[simp] theorem intermediate_apply (j : J) (f : intermediateSpace I J hIJ Λ) (t : J) :
    (intermediate I J hIJ Λ j f).val t = f.val (t * j) := rfl

private def vectorSlice (f : space I Λ) (g : G) : intermediateSpace I J hIJ Λ := by
  refine ⟨fun j => f.val (j.val * g), ?_, ?_⟩
  · intro i j
    change f.val (i.val.val * j.val * g) = Λ ⟨i.val.val, i.property⟩ (f.val (j.val * g))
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

private theorem vectorSlice_mem (f : space I Λ) :
    vectorSlice I J hIJ Λ f ∈ space J (intermediate I J hIJ Λ) := by
  constructor
  · intro j g
    apply Subtype.ext
    funext t
    exact congrArg f.val (mul_assoc t.val j.val g).symm
  · obtain ⟨S, hS⟩ := f.property.2
    refine ⟨S, fun g hg => ?_⟩
    have hne : ∃ j : J, f.val (j.val * g) ≠ 0 := by
      by_contra! h
      exact hg (Subtype.ext (funext h))
    obtain ⟨j, hj⟩ := hne
    obtain ⟨i, s, hs, heq⟩ := hS _ hj
    refine ⟨j⁻¹ * ⟨i.val, hIJ i.property⟩, s, hs, ?_⟩
    change g = j.val⁻¹ * i.val * s
    rw [mul_assoc, ← heq, inv_mul_cancel_left]

private theorem vectorEval_mem (f : space J (intermediate I J hIJ Λ)) :
    (fun g => (f.val g).val 1) ∈ space I Λ := by
  constructor
  · intro i g
    let k : K := ⟨⟨i.val, hIJ i.property⟩, i.property⟩
    change (f.val (k.val.val * g)).val 1 = _
    rw [f.property.1 k.val g, intermediate_apply, one_mul]
    have h := (f.val g).property.1 k 1
    rw [mul_one] at h
    exact h
  · obtain ⟨S, hS⟩ := f.property.2
    have hsupport (s : G) := (f.val s).property.2
    unfold FiniteSupportMod at hsupport
    choose T hT using hsupport
    refine ⟨S.biUnion (fun s => (T s).image (fun j => j.val * s)), fun g hg => ?_⟩
    change (f.val g).val 1 ≠ 0 at hg
    have hne : f.val g ≠ 0 := fun h => hg (by rw [h]; rfl)
    obtain ⟨j, s, hs, rfl⟩ := hS g hne
    rw [f.property.1, intermediate_apply, one_mul] at hg
    obtain ⟨i, t, ht, heq⟩ := hT s j hg
    refine ⟨⟨i.val.val, i.property⟩, t.val * s,
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
    rw [heq]
    exact mul_assoc _ _ _

/-- The direct and successive compact inductions are linearly equivalent. -/
def transitivityEquiv : space I Λ ≃ₗ[ℂ] space J (intermediate I J hIJ Λ) where
  toFun f := ⟨_, vectorSlice_mem I J hIJ Λ f⟩
  invFun f := ⟨_, vectorEval_mem I J hIJ Λ f⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    exact congrArg f.val (one_mul g)
  right_inv f := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext j
    change (f.val (j.val * g)).val 1 = (f.val g).val j
    rw [f.property.1, intermediate_apply, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transitivityEquiv_rep (g : G) (f : space I Λ) :
    transitivityEquiv I J hIJ Λ (rep I Λ g f) =
      rep J (intermediate I J hIJ Λ) g (transitivityEquiv I J hIJ Λ f) := by
  apply Subtype.ext
  funext t
  apply Subtype.ext
  funext j
  exact congrArg f.val (mul_assoc j.val t g)

theorem transitivity_vector (ρ : Representation ℂ G W) (h : IsInduced I Λ ρ) :
    IsInduced J (intermediate I J hIJ Λ) ρ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (transitivityEquiv I J hIJ Λ), fun g w => ?_⟩
  rw [LinearEquiv.trans_apply, he, transitivityEquiv_rep]
  rfl

end Transitivity

section Dimension

variable (H : Subgroup G) (Λ : Representation ℂ H V)

/-- Inversion labels right cosets by the usual left coset space. -/
private def label (g : G) : G ⧸ H := QuotientGroup.mk g⁻¹

private def reprCoset (q : G ⧸ H) : G := q.out⁻¹

private theorem label_reprCoset (q : G ⧸ H) : label H (reprCoset H q) = q := by
  unfold label reprCoset
  rw [inv_inv, QuotientGroup.out_eq']

private theorem label_mul (i : H) (g : G) : label H (i.val * g) = label H g := by
  apply QuotientGroup.eq.mpr
  simp

private def offset (g : G) : H := by
  refine ⟨g * (reprCoset H (label H g))⁻¹, ?_⟩
  have h : label H g = label H (reprCoset H (label H g)) := (label_reprCoset H _).symm
  unfold label at h
  simpa only [label, inv_inv] using QuotientGroup.eq.mp h

private theorem offset_mul (i : H) (g : G) : offset H (i.val * g) = i * offset H g := by
  apply Subtype.ext
  change i.val * g * (reprCoset H (label H (i.val * g)))⁻¹ =
    i.val * (g * (reprCoset H (label H g))⁻¹)
  rw [label_mul, mul_assoc]

private theorem offset_reprCoset (q : G ⧸ H) : offset H (reprCoset H q) = 1 := by
  apply Subtype.ext
  change reprCoset H q * (reprCoset H (label H (reprCoset H q)))⁻¹ = 1
  rw [label_reprCoset, mul_inv_cancel]

private theorem offset_spec (g : G) : (offset H g).val * reprCoset H (label H g) = g :=
  inv_mul_cancel_right _ _

private theorem extend_mem (hi : H.index ≠ 0) (v : (G ⧸ H) → V) :
    (fun g => Λ (offset H g) (v (label H g))) ∈ space H Λ := by
  letI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
  letI := Fintype.ofFinite (G ⧸ H)
  constructor
  · intro i g
    dsimp only
    rw [offset_mul, label_mul, map_mul]
    rfl
  · refine ⟨Finset.univ.image (reprCoset H), fun g _ =>
      ⟨offset H g, reprCoset H (label H g), ?_, (offset_spec H g).symm⟩⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

/-- Coordinates by evaluation at a representative of every right coset. -/
def evalCosets (hi : H.index ≠ 0) : space H Λ ≃ₗ[ℂ] ((G ⧸ H) → V) where
  toFun f q := f.val (reprCoset H q)
  invFun v := ⟨_, extend_mem H Λ hi v⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change Λ (offset H g) (f.val (reprCoset H (label H g))) = f.val g
    rw [← f.property.1, offset_spec]
  right_inv v := by
    funext q
    change Λ (offset H (reprCoset H q)) (v (label H (reprCoset H q))) = v q
    rw [offset_reprCoset, label_reprCoset, map_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ V]

theorem finiteDimensional_space (hi : H.index ≠ 0) :
    FiniteDimensional ℂ (space H Λ) := by
  letI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
  exact (evalCosets H Λ hi).symm.finiteDimensional

theorem finrank_space (hi : H.index ≠ 0) :
    Module.finrank ℂ (space H Λ) = H.index * Module.finrank ℂ V := by
  letI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
  letI := Fintype.ofFinite (G ⧸ H)
  rw [(evalCosets H Λ hi).finrank_eq, Module.finrank_pi_fintype, Subgroup.index_eq_card]
  simp [Nat.card_eq_fintype_card]

end Dimension

variable (I J : Subgroup G) (hIJ : I ≤ J) (Λ : Representation ℂ I V)
  [FiniteDimensional ℂ V]

theorem finiteDimensional_intermediate (hi : I.relIndex J ≠ 0) :
    FiniteDimensional ℂ (intermediateSpace I J hIJ Λ) :=
  finiteDimensional_space _ _ hi

theorem finrank_intermediate (hi : I.relIndex J ≠ 0) :
    Module.finrank ℂ (intermediateSpace I J hIJ Λ) = I.relIndex J * Module.finrank ℂ V :=
  finrank_space _ _ hi

end

end GL3LLC.VectorInduction
