import GL3LLC.ConcreteGL3Section17Compatibility

namespace GL3LLC

/-!
# Reduced concrete Section 17 input

The manuscript's matching relation is the determinant/all-twisted-epsilon
relation (references/GL3_local.tex, the matching definition used in Section
17).  Consequently common-twist invariance is derived here from the exact
local-factor identification and epsilon transport, rather than recorded as a
second independent premise.  The remaining Section 17 inputs are unchanged:
prime-Swan matching, conductor lowering, Weil totality, and local converse
remain explicit fields because their manuscript proofs or cited theorems have
not been formalized in this repository.
-/

structure ConcreteGL3Section17CoreInputs
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : GL3EpsilonTwistCompatibility twisting
  family : UnramifiedCubicFamily F W
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  matching_is_local_factor_relation :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      matching π σ ↔ GL3Matching π σ
  primeSwanMatching :
    ∀ (π : SupercuspidalGL3 F), PrimeToThreePositive π.swanConductor →
      ∃! (σ : IrreducibleWeil3 F W), matching π σ
  automorphicConductorLowering :
    ∀ (π : SupercuspidalGL3 F), ¬ family.automorphicMember π →
      ∃ χ, PrimeToThreePositive
        (twisting.automorphic.act π χ).swanConductor
  weilTotality : ∀ σ : IrreducibleWeil3 F W, ∃ π, matching π σ
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W) (π₁ π₂ : SupercuspidalGL3 F),
      matching π₁ σ → matching π₂ σ → π₁ = π₂

noncomputable def ConcreteGL3Section17CoreInputs.toFull
    {F : Type u} {W : Type v} [Monoid F]
    (C : ConcreteGL3Section17CoreInputs F W) :
    ConcreteGL3Section17Inputs F W :=
  { twisting := C.twisting
    family := C.family
    matching := C.matching
    matching_is_local_factor_relation := C.matching_is_local_factor_relation
    matching_twist_invariant := by
      intro π σ χ
      exact matching_twist_invariant_of_local_factor_data C.twisting
        { matching := C.matching
          matching_iff := C.matching_is_local_factor_relation
          epsilon := C.epsilonCompatibility } π σ χ
    primeSwanMatching := C.primeSwanMatching
    automorphicConductorLowering := C.automorphicConductorLowering
    weilTotality := C.weilTotality
    localConverse := C.localConverse }

theorem concrete_GL3_bijection_of_core_inputs
    {F : Type u} {W : Type v} [Monoid F]
    (C : ConcreteGL3Section17CoreInputs F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, C.matching π (e π) := by
  simpa [ConcreteGL3Section17CoreInputs.toFull] using
    concrete_GL3_bijection C.toFull

end GL3LLC
