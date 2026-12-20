import GL3LLC.Trusted

/-!
# Section 17: counting, conductor lowering, and uniqueness

The theorems here formalize the logical steps used in the proof of the
supercuspidal correspondence.  Deep representation-theoretic inputs are
parameters; the deductions made from them are checked by Lean.
-/

namespace GL3LLC

universe u v w

section FiniteMatching

variable {A : Type u} {G : Type v} [Fintype A] [Fintype G]

/-- **Finite matching relation (Section 17).**
If every automorphic object has a match, a Weil object matches at most one
automorphic object, and the two finite normalized sets have equal cardinality,
then the relation is the graph of a bijection. -/
theorem finite_matching_equiv
    (R : Matching A G)
    (hleft : ∀ a, ∃ g, R a g)
    (hright : ∀ g a₁ a₂, R a₁ g → R a₂ g → a₁ = a₂)
    (hcard : Fintype.card A = Fintype.card G) :
    ∃ e : A ≃ G, ∀ a, R a (e a) := by
  classical
  choose f hf using hleft
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    apply hright (f a₁) a₁ a₂ (hf a₁)
    simpa [h] using hf a₂
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective f hbij, fun a => hf a⟩

/-- Under the hypotheses of the normalized counting argument, every
automorphic object has exactly one matching Weil object. -/
theorem finite_matching_left_unique
    (R : Matching A G)
    (hleft : ∀ a, ∃ g, R a g)
    (hright : ∀ g a₁ a₂, R a₁ g → R a₂ g → a₁ = a₂)
    (hcard : Fintype.card A = Fintype.card G) :
    ∀ a, ∃! g, R a g := by
  classical
  choose f hf using hleft
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    apply hright (f a₁) a₁ a₂ (hf a₁)
    simpa [h] using hf a₂
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  intro a
  refine ⟨f a, hf a, ?_⟩
  intro g hg
  obtain ⟨a', ha'⟩ := hbij.surjective g
  have hrel : R a' g := by
    simpa [ha'] using hf a'
  have haa' : a = a' := hright g a a' hg hrel
  subst a'
  simpa using ha'.symm

/-- The same hypotheses also force every Weil object to occur, and to occur
for exactly one automorphic object. -/
theorem finite_matching_right_unique
    (R : Matching A G)
    (hleft : ∀ a, ∃ g, R a g)
    (hright : ∀ g a₁ a₂, R a₁ g → R a₂ g → a₁ = a₂)
    (hcard : Fintype.card A = Fintype.card G) :
    ∀ g, ∃! a, R a g := by
  classical
  choose f hf using hleft
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    apply hright (f a₁) a₁ a₂ (hf a₁)
    simpa [h] using hf a₂
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  intro g
  obtain ⟨a, ha⟩ := hbij.surjective g
  have hag : R a g := by
    simpa [ha] using hf a
  refine ⟨a, hag, ?_⟩
  intro a' ha'
  exact hright g a' a ha' hag

end FiniteMatching

section ConductorLowering

variable {X : Type u}

/-- **Termination of conductor lowering (Section 17).**
A strictly conductor-lowering move inside a twist-equivalence class cannot
continue forever.  Hence every class reaches conductor zero or a positive
conductor not divisible by three. -/
theorem conductor_lowering_terminates
    (c : X → Nat)
    (T : X → X → Prop)
    (hT : Equivalence T)
    (lower :
      ∀ x, 0 < c x → 3 ∣ c x →
        ∃ y, T x y ∧ c y < c x) :
    ∀ x, ∃ y, T x y ∧ ReducedConductor (c y) := by
  intro x
  let P : Nat → Prop :=
    fun n => ∀ x, c x = n → ∃ y, T x y ∧ ReducedConductor (c y)
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro x hx
        by_cases hzero : c x = 0
        · exact ⟨x, hT.refl x, Or.inl hzero⟩
        · have hpos : 0 < c x := Nat.pos_of_ne_zero hzero
          by_cases hdiv : 3 ∣ c x
          · obtain ⟨y, hxy, hylt⟩ := lower x hpos hdiv
            have hylt' : c y < n := by simpa [hx] using hylt
            obtain ⟨z, hyz, hz⟩ := ih (c y) hylt' y rfl
            exact ⟨z, hT.trans hxy hyz, hz⟩
          · exact ⟨x, hT.refl x, Or.inr ⟨hpos, hdiv⟩⟩
  exact hP (c x) x rfl

/-- Once conductor zero is known to lie in a distinguished twist-invariant
family, an object outside that family lowers to positive conductor prime to
three.  This is the abstract form of excluding the unramified-cubic endpoint. -/
theorem conductor_lowering_avoids_zero
    (c : X → Nat)
    (T : X → X → Prop)
    (hT : Equivalence T)
    (distinguished : X → Prop)
    (hdist : ∀ {x y}, T x y → (distinguished x ↔ distinguished y))
    (hzero : ∀ x, c x = 0 → distinguished x)
    (lower :
      ∀ x, 0 < c x → 3 ∣ c x →
        ∃ y, T x y ∧ c y < c x)
    {x : X} (hx : ¬ distinguished x) :
    ∃ y, T x y ∧ PrimeToThreePositive (c y) := by
  obtain ⟨y, hxy, hy⟩ :=
    conductor_lowering_terminates c T hT lower x
  rcases hy with hy0 | hyprime
  · have hyd : distinguished y := hzero y hy0
    have hxd : distinguished x := (hdist hxy).2 hyd
    exact (hx hxd).elim
  · exact ⟨y, hxy, hyprime⟩

end ConductorLowering

section TwistTransport

variable {A : Type u} {G : Type v} {C : Type w}

/-- A common twist can be removed from a matching identity when matching is
twist-invariant. -/
theorem matching_untwist
    (R : Matching A G)
    (twA : A → C → A)
    (twG : G → C → G)
    (hinv : ∀ a g χ, R a g ↔ R (twA a χ) (twG g χ))
    {a : A} {g : G} {χ : C}
    (h : R (twA a χ) (twG g χ)) :
    R a g :=
  (hinv a g χ).2 h

/-- Existence of a match descends from a common twist when twisting the Weil
side has an inverse. -/
theorem matching_exists_after_untwist
    (R : Matching A G)
    (twA : A → C → A)
    (twG : G → C → G)
    (inv : C → C)
    (hinv : ∀ a g χ, R a g ↔ R (twA a χ) (twG g χ))
    (hG : ∀ g χ, twG (twG g (inv χ)) χ = g)
    {a : A} {χ : C}
    (h : ∃ g, R (twA a χ) g) :
    ∃ g, R a g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨twG g (inv χ), ?_⟩
  apply (hinv a (twG g (inv χ)) χ).2
  simpa [hG] using hg

/-- Uniqueness also descends from a common twist when the twist is reversible
on both sides. -/
theorem matching_unique_after_untwist
    (R : Matching A G)
    (twA : A → C → A)
    (twG : G → C → G)
    (inv : C → C)
    (hinv : ∀ a g χ, R a g ↔ R (twA a χ) (twG g χ))
    (hG : ∀ g χ, twG (twG g χ) (inv χ) = g)
    {a : A} {χ : C}
    (hunique : ∀ g₁ g₂,
      R (twA a χ) g₁ → R (twA a χ) g₂ → g₁ = g₂) :
    ∀ g₁ g₂, R a g₁ → R a g₂ → g₁ = g₂ := by
  intro g₁ g₂ h₁ h₂
  have h₁' : R (twA a χ) (twG g₁ χ) := (hinv a g₁ χ).1 h₁
  have h₂' : R (twA a χ) (twG g₂ χ) := (hinv a g₂ χ).1 h₂
  have htw : twG g₁ χ = twG g₂ χ := hunique _ _ h₁' h₂'
  have := congrArg (fun g => twG g (inv χ)) htw
  simpa [hG] using this

end TwistTransport

section Minimality

variable {A : Type u} {G : Type v} {C : Type w}

/-- **Minimal-conductor contradiction (Section 17).**
If matching identifies conductors before and after every common twist, then a
minimal automorphic representative cannot match a Weil representative that has
a strictly conductor-lowering twist. -/
theorem no_lowering_twist_at_minimal_match
    (R : Matching A G)
    (cA : A → Nat)
    (cG : G → Nat)
    (twA : A → C → A)
    (twG : G → C → G)
    {a : A} {g : G}
    (hmatch : R a g)
    (hbase : R a g → cA a = cG g)
    (htwisted : ∀ χ, R a g → cA (twA a χ) = cG (twG g χ))
    (hminimal : ∀ χ, cA a ≤ cA (twA a χ)) :
    ¬ ∃ χ, cG (twG g χ) < cG g := by
  rintro ⟨χ, hlower⟩
  have h0 : cA a = cG g := hbase hmatch
  have hχ : cA (twA a χ) = cG (twG g χ) := htwisted χ hmatch
  have hle : cG g ≤ cG (twG g χ) := by
    simpa [h0, hχ] using hminimal χ
  exact (Nat.not_lt_of_ge hle) hlower

end Minimality



section FullReduction

variable {A : Type u} {G : Type v} {C : Type w}

/-- **Full Section-17 reduction.**
This packages the final automorphic-side argument without assuming the desired
correspondence. The special family and the positive prime-to-three range are
the two base cases supplied by earlier mathematics; every other object is
twisted into the latter range. Reversible common twisting then transports both
existence and uniqueness back to the original object. -/
theorem unique_matching_after_reduction
    (R : Matching A G)
    (cA : A → Nat)
    (twA : A → C → A)
    (twG : G → C → G)
    (inv : C → C)
    (special : A → Prop)
    (htwist : ∀ a g chi, R a g ↔ R (twA a chi) (twG g chi))
    (hG_inv_then_twist : ∀ g chi, twG (twG g (inv chi)) chi = g)
    (hG_twist_then_inv : ∀ g chi, twG (twG g chi) (inv chi) = g)
    (hspecial : ∀ a, special a → ∃! g, R a g)
    (hlower :
      ∀ a, ¬ special a →
        ∃ chi, PrimeToThreePositive (cA (twA a chi)))
    (hprime :
      ∀ a, PrimeToThreePositive (cA a) → ∃! g, R a g) :
    ∀ a, ∃! g, R a g := by
  intro a
  by_cases ha : special a
  · exact hspecial a ha
  · obtain ⟨chi, hred⟩ := hlower a ha
    obtain ⟨g0, hg0, huniq0⟩ := hprime (twA a chi) hred
    have hex : ∃ g, R a g :=
      matching_exists_after_untwist R twA twG inv htwist
        hG_inv_then_twist ⟨g0, hg0⟩
    have hpair :
        ∀ g1 g2,
          R (twA a chi) g1 → R (twA a chi) g2 → g1 = g2 := by
      intro g1 g2 h1 h2
      exact (huniq0 g1 h1).trans (huniq0 g2 h2).symm
    have hunique :
        ∀ g1 g2, R a g1 → R a g2 → g1 = g2 :=
      matching_unique_after_untwist R twA twG inv htwist
        hG_twist_then_inv hpair
    obtain ⟨g, hg⟩ := hex
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    exact hunique g' g hg' hg

end FullReduction

end GL3LLC
