import GL3LLC.ConcreteGL3TwistCompatibility

namespace GL3LLC

/-!
# Section 17 local-factor compatibility

The manuscript defines matching by central-character/determinant equality and
equality of every character-twisted epsilon factor (references/GL3_local.tex,
Theorem `thm:matching`, and the matching relation used in Section 17).  This
file proves the corresponding common-twist invariance once that definition is
identified with the concrete relation and the two epsilon-factor transport
identities are supplied.  Thus the invariance step is not an additional
Section 17 hypothesis; the analytic transport identities remain explicit
inputs.
-/

structure GL3MatchingLocalFactorData
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W) where
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  matching_iff :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      matching π σ ↔ GL3Matching π σ
  epsilon : GL3EpsilonTwistCompatibility D

theorem matching_twist_invariant_of_local_factor_data
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W)
    (C : GL3MatchingLocalFactorData D)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (χ : QuasiCharacter F) :
    C.matching π σ ↔
      C.matching (D.automorphic.act π χ) (D.weil.act σ χ) := by
  constructor
  · intro h
    apply (C.matching_iff _ _).2
    apply
      (GL3Matching.twist_invariant_of_epsilon_compatibility D C.epsilon
        π σ χ).1
    exact (C.matching_iff _ _).1 h
  · intro h
    apply (C.matching_iff _ _).2
    apply
      (GL3Matching.twist_invariant_of_epsilon_compatibility D C.epsilon
        π σ χ).2
    exact (C.matching_iff _ _).1 h

end GL3LLC
