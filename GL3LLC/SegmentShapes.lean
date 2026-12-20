import GL3LLC.SegmentData

/-!
# The five shapes of block data of total dimension three

Removing a single irreducible block of dimension three leaves exactly
the four forms of the nonsupercuspidal parameters. The argument applies
to Weil and automorphic data alike and allows repeated characters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.Blocks

variable {F : Type} [Field F] [TopologicalSpace F] {T U : Type 1}

private theorem zero_or_cons {α : Type*} (s : Multiset α) :
    s = 0 ∨ ∃ a t, s = a ::ₘ t := by
  by_cases h : s = 0
  · exact Or.inl h
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  exact Or.inr ⟨a, Multiset.exists_cons_of_mem ha⟩

private theorem dim_one (b : Block F T U) (h : b.dim = 1) :
    ∃ χ, b = .line χ 0 := by
  cases b with
  | line χ m => exact ⟨χ, by rw [show m = 0 by simp [Block.dim] at h; exact h]⟩
  | two | three => simp [Block.dim] at h

private theorem dim_two (b : Block F T U) (h : b.dim = 2) :
    (∃ t, b = .two t) ∨ ∃ χ, b = .line χ 1 := by
  cases b with
  | line χ m => exact Or.inr ⟨χ, by rw [show m = 1 by simp [Block.dim] at h; exact h]⟩
  | two t => exact Or.inl ⟨t, rfl⟩
  | three => simp [Block.dim] at h

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- Exhaustive list of the possible multisets, including multiplicities. -/
theorem shapes (l : Blocks F T U) :
    (∃ u, l.val = {Block.three u}) ∨
    (∃ t χ, l.val = {Block.two t, Block.line χ 0}) ∨
    (∃ χ η ζ, l.val = {Block.line χ 0, Block.line η 0, Block.line ζ 0}) ∨
    (∃ χ, l.val = {Block.line χ 2}) ∨
    (∃ χ η, l.val = {Block.line χ 1, Block.line η 0}) := by
  obtain ⟨s, hs⟩ := l
  change Block.total s = 3 at hs
  rcases zero_or_cons s with rfl | ⟨a, t, rfl⟩
  · simp [Block.total] at hs
  have ha := a.pos
  rcases zero_or_cons t with rfl | ⟨b, t, rfl⟩
  · cases a with
    | line χ m =>
      simp [Block.total, Block.dim] at hs
      subst m
      exact .inr (.inr (.inr (.inl ⟨χ, rfl⟩)))
    | two => simp [Block.total, Block.dim] at hs
    | three u => exact .inl ⟨u, rfl⟩
  have hb := b.pos
  right
  rcases zero_or_cons t with rfl | ⟨c, t, rfl⟩
  · simp [Block.total] at hs
    by_cases h : a.dim = 2
    · obtain ⟨η, rfl⟩ := dim_one b (by omega)
      rcases dim_two a h with ⟨t, rfl⟩ | ⟨χ, rfl⟩
      · exact .inl ⟨t, η, rfl⟩
      · exact .inr (.inr (.inr ⟨χ, η, rfl⟩))
    · have h' : b.dim = 2 := by omega
      obtain ⟨η, rfl⟩ := dim_one a (by omega)
      rcases dim_two b h' with ⟨t, rfl⟩ | ⟨χ, rfl⟩
      · exact .inl ⟨t, η, Multiset.cons_swap (Block.line η 0 : Block F T U) (.two t) 0⟩
      · exact .inr (.inr (.inr ⟨χ, η, Multiset.cons_swap (Block.line η 0 : Block F T U) (.line χ 1) 0⟩))
  have hc := c.pos
  rcases zero_or_cons t with rfl | ⟨d, t, rfl⟩
  · simp [Block.total] at hs
    have h : a.dim = 1 ∧ b.dim = 1 ∧ c.dim = 1 := by omega
    obtain ⟨χ, rfl⟩ := dim_one a h.1
    obtain ⟨η, rfl⟩ := dim_one b h.2.1
    obtain ⟨ζ, rfl⟩ := dim_one c h.2.2
    exact .inr (.inl ⟨χ, η, ζ, rfl⟩)
  · have hd := d.pos
    simp [Block.total] at hs
    omega

theorem single_injective : Function.Injective (single (F := F) (T := T) (U := U)) := by
  intro u v h
  exact Block.three.inj (Multiset.singleton_inj.mp (congrArg Subtype.val h))

theorem mem_range_single_iff (l : Blocks F T U) :
    l ∈ Set.range single ↔ ∃ u, l.val = {Block.three u} := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Subtype.ext hu.symm⟩

/-- The four remaining forms are precisely the complement of the
single irreducible three-dimensional block. -/
theorem not_mem_range_single_iff (l : Blocks F T U) :
    l ∉ Set.range single ↔
    (∃ t χ, l.val = {Block.two t, Block.line χ 0}) ∨
    (∃ χ η ζ, l.val = {Block.line χ 0, Block.line η 0, Block.line ζ 0}) ∨
    (∃ χ, l.val = {Block.line χ 2}) ∨
    (∃ χ η, l.val = {Block.line χ 1, Block.line η 0}) := by
  rw [mem_range_single_iff]
  refine ⟨l.shapes.resolve_left, ?_⟩
  rintro (⟨t, χ, h⟩ | ⟨χ, η, ζ, h⟩ | ⟨χ, h⟩ | ⟨χ, η, h⟩) ⟨u, hu⟩ <;>
    have hmem : Block.three u ∈ l.val := by rw [hu]; simp
  all_goals simp [h] at hmem

end GL3LLC.Full.Blocks
