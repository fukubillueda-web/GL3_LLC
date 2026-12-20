import GL3LLC.Section17

/-!
# Normalized finite counting for Section 17

The manuscript's Proposition `prop:prime-Swan-correspondence` uses a finite
normalized count.  This file proves the counting step itself.  The finite
normalized carrier, left existence from the explicit construction, fixed-Weil
uniqueness from local converse, and equality of the two normalized cardinalities
are explicit premises; none is silently replaced by the final correspondence.
-/

namespace GL3LLC

universe u v

section

variable {A : Type u} {G : Type v}

structure NormalizedPrimeSwanCountingData
    (R : Matching A G) (swA : A → Nat) (swG : G → Nat) (m : Nat)
    [Fintype {a : A // swA a = m}]
    [Fintype {g : G // swG g = m}] where
  left_exists : ∀ a, swA a = m →
    ∃ g, swG g = m ∧ R a g
  right_unique : ∀ g, swG g = m →
    ∀ a₁ a₂, R a₁ g → R a₂ g → a₁ = a₂
  normalized_cardinality :
    Fintype.card {a : A // swA a = m} =
      Fintype.card {g : G // swG g = m}

theorem normalized_prime_swan_matching
    {R : Matching A G} {swA : A → Nat} {swG : G → Nat} {m : Nat}
    [Fintype {a : A // swA a = m}]
    [Fintype {g : G // swG g = m}]
    (D : NormalizedPrimeSwanCountingData R swA swG m) :
    ∀ a, swA a = m →
      ∃! g, swG g = m ∧ R a g := by
  let R₀ : {a : A // swA a = m} → {g : G // swG g = m} → Prop :=
    fun a g => R a.1 g.1
  have hleft : ∀ a : {a : A // swA a = m}, ∃ g, R₀ a g := by
    intro a
    obtain ⟨g, hg, hR⟩ := D.left_exists a.1 a.2
    exact ⟨⟨g, hg⟩, hR⟩
  have hright : ∀ (g : {g : G // swG g = m}),
      ∀ (a₁ a₂ : {a : A // swA a = m}),
      R₀ a₁ g → R₀ a₂ g → a₁ = a₂ := by
    intro g a₁ a₂ h₁ h₂
    apply Subtype.ext
    exact D.right_unique g.1 g.2 a₁.1 a₂.1 h₁ h₂
  have huniq : ∀ a : {a : A // swA a = m}, ∃! g, R₀ a g :=
    finite_matching_left_unique R₀ hleft hright D.normalized_cardinality
  intro a ha
  obtain ⟨g, hg, hgu⟩ := huniq ⟨a, ha⟩
  refine ⟨g.1, ⟨g.2, hg⟩, ?_⟩
  intro g' hg'
  obtain ⟨hg'm, hg'R⟩ := hg'
  have hsub : (⟨g', hg'm⟩ : {g : G // swG g = m}) = g :=
    hgu ⟨g', hg'm⟩ hg'R
  exact congrArg Subtype.val hsub

/- The same finite injection also exhausts the normalized Weil carrier.  This
   is the reverse half of the manuscript's finite-count argument: it is not a
   new correspondence hypothesis, but follows from left existence, uniqueness
   on the fixed Weil side, and equality of the two normalized cardinalities. -/
theorem normalized_prime_swan_matching_reverse
    {R : Matching A G} {swA : A → Nat} {swG : G → Nat} {m : Nat}
    [Fintype {a : A // swA a = m}]
    [Fintype {g : G // swG g = m}]
    (D : NormalizedPrimeSwanCountingData R swA swG m) :
    ∀ g, swG g = m →
      ∃! a, swA a = m ∧ R a g := by
  classical
  let R₀ : {a : A // swA a = m} → {g : G // swG g = m} → Prop :=
    fun a g => R a.1 g.1
  have hleft : ∀ a : {a : A // swA a = m}, ∃ g, R₀ a g := by
    intro a
    obtain ⟨g, hg, hR⟩ := D.left_exists a.1 a.2
    exact ⟨⟨g, hg⟩, hR⟩
  have hright : ∀ (g : {g : G // swG g = m}),
      ∀ (a₁ a₂ : {a : A // swA a = m}),
      R₀ a₁ g → R₀ a₂ g → a₁ = a₂ := by
    intro g a₁ a₂ h₁ h₂
    apply Subtype.ext
    exact D.right_unique g.1 g.2 a₁.1 a₂.1 h₁ h₂
  have huniq : ∀ a : {a : A // swA a = m}, ∃! g, R₀ a g :=
    finite_matching_left_unique R₀ hleft hright D.normalized_cardinality
  choose f hf hfu using huniq
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    exact hright (f a₁) a₁ a₂ (hf a₁) (by simpa [h] using hf a₂)
  have hsurj : Function.Surjective f := by
    intro g
    by_contra hnot
    have hnot' : ¬ Function.Surjective f := by
      intro hsurj
      exact hnot (hsurj g)
    have hlt := Fintype.card_lt_of_injective_not_surjective f hinj hnot'
    rw [D.normalized_cardinality] at hlt
    exact (Nat.lt_irrefl _ hlt)
  intro g hg
  obtain ⟨a, ha⟩ := hsurj ⟨g, hg⟩
  have hR : R a.1 g := by
    have hfa := hf a
    rw [ha] at hfa
    simpa [R₀] using hfa
  refine ⟨a.1, ⟨a.2, hR⟩, ?_⟩
  intro a' ha'
  obtain ⟨ha'm, ha'R⟩ := ha'
  exact congrArg Subtype.val
    (hright ⟨g, hg⟩ ⟨a', ha'm⟩ a ha'R hR)

/-- The normalized count gives the unqualified prime-Swan matching statement
once matching is known to preserve the Swan conductor.  The preservation
certificate is explicit: the finite counting argument alone only controls
the normalized Weil subtype. -/
theorem prime_swan_matching_of_normalized_count
    {R : Matching A G} {swA : A → Nat} {swG : G → Nat} {m : Nat}
    [Fintype {a : A // swA a = m}]
    [Fintype {g : G // swG g = m}]
    (D : NormalizedPrimeSwanCountingData R swA swG m)
    (hpreserve : ∀ a g, R a g → swG g = swA a) :
    ∀ a, PrimeToThreePositive (swA a) →
      swA a = m → ∃! g, R a g := by
  intro a _ ha
  obtain ⟨g, hg, huniq⟩ := normalized_prime_swan_matching D a ha
  refine ⟨g, hg.2, ?_⟩
  intro g' hR
  have hg'm : swG g' = m := by
    rw [hpreserve a g' hR, ha]
  exact huniq g' ⟨hg'm, hR⟩

end

end GL3LLC
