import GL3LLC.ConcreteGL3Interfaces

namespace GL3LLC

/-!
The concrete Section 17 interface records common-twist invariance as an input.
This file separates the algebraic part of that statement from the analytic
twisting formula.  Once the two epsilon-factor transport identities are
supplied, invariance of determinant-plus-all-twists matching is proved here.
-/

structure GL3EpsilonTwistCompatibility
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W) where
  automorphic : ∀ (π : SupercuspidalGL3 F) (χ ν : QuasiCharacter F) (s : ℂ),
    (D.automorphic.act π χ).epsilonFactor ν s =
      π.epsilonFactor (quasiCharacterMul ν χ) s
  weil : ∀ (σ : IrreducibleWeil3 F W) (χ ν : QuasiCharacter F) (s : ℂ),
    (D.weil.act σ χ).epsilonFactor ν s =
      σ.epsilonFactor (quasiCharacterMul ν χ) s

theorem GL3Matching.twist_forward_of_epsilon_compatibility
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W)
    (T : GL3EpsilonTwistCompatibility D)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (χ : QuasiCharacter F) :
    GL3Matching π σ →
    GL3Matching (D.automorphic.act π χ) (D.weil.act σ χ) := by
  rintro ⟨hdet, heps⟩
  refine ⟨?_, ?_⟩
  · rw [D.automorphicCentralCharacter_twist,
      D.weilDeterminant_twist, hdet]
  · intro ν s
    rw [T.automorphic, T.weil, heps]

theorem GL3Matching.twist_invariant_of_epsilon_compatibility
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W)
    (T : GL3EpsilonTwistCompatibility D)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (χ : QuasiCharacter F) :
    GL3Matching π σ ↔
      GL3Matching (D.automorphic.act π χ) (D.weil.act σ χ) := by
  constructor
  · exact GL3Matching.twist_forward_of_epsilon_compatibility D T π σ χ
  · intro h
    have hback :=
      GL3Matching.twist_forward_of_epsilon_compatibility D T
        (D.automorphic.act π χ) (D.weil.act σ χ)
        (quasiCharacterInv χ)
    have hpair := hback h
    rw [D.automorphic.act_then_inv π χ,
      D.weil.act_then_inv σ χ] at hpair
    exact hpair

end GL3LLC
