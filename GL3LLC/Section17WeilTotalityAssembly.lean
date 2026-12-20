import GL3LLC.Section17ConductorLoweringAssembly

/-!
# Explicit Weil-side Section 17 transport

The manuscript's Weil-side totality proof first lowers a Weil object, applies
the prime-Swan correspondence, and then untwists.  This file proves exactly
that transport.  The one-step/iterated Weil conductor-lowering statement is
left as an explicit hypothesis, as are the special-family pairing and the
prime-Swan matching theorem.  Thus no Weil totality conclusion is hidden in
an interface.
-/

namespace GL3LLC

universe u v w

section

variable {A : Type u} {G : Type v} {K : Type w} [Monoid K]

theorem matching_exists_after_weil_twist
    (R : Matching A G)
    (aAction : QuasiCharacterAction A K)
    (gAction : QuasiCharacterAction G K)
    (twistInvariant :
      ∀ a g χ, R a g ↔
        R (aAction.act a χ) (gAction.act g χ))
    {g : G} {χ : QuasiCharacter K}
    (hprime : ∃ a, R a (gAction.act g χ)) :
    ∃ a, R a g := by
  obtain ⟨a, ha⟩ := hprime
  refine ⟨aAction.act a (quasiCharacterInv χ), ?_⟩
  apply (twistInvariant
    (aAction.act a (quasiCharacterInv χ)) g χ).2
  have hinv := aAction.inv_then_act a χ
  rw [hinv]
  exact ha

theorem weil_totality_of_lowering
    (R : Matching A G)
    (aAction : QuasiCharacterAction A K)
    (gAction : QuasiCharacterAction G K)
    (conductor : G → Nat)
    (special : G → Prop)
    (twistInvariant :
      ∀ a g χ, R a g ↔
        R (aAction.act a χ) (gAction.act g χ))
    (special_pairing : ∀ g, special g → ∃ a, R a g)
    (prime_matching : ∀ g, PrimeToThreePositive (conductor g) →
      ∃ a, R a g)
    (weil_lowering : ∀ g, ¬ special g →
      ∃ χ, PrimeToThreePositive (conductor (gAction.act g χ))) :
    ∀ g, ∃ a, R a g := by
  intro g
  by_cases hg : special g
  · exact special_pairing g hg
  · obtain ⟨χ, hχ⟩ := weil_lowering g hg
    apply matching_exists_after_weil_twist R aAction gAction twistInvariant
    exact prime_matching (gAction.act g χ) hχ

end

end GL3LLC
