import GL3LLC.Section17FiniteCarrierCounting
import GL3LLC.ConcreteGL3WeilTotality

namespace GL3LLC

universe u v

/-!
# Converting the normalized Section 17 witness to the concrete count family

`ConcreteSection17NormalizedCountWitness` contains the two normalized orbit
presentations and their Fourier equivalence.  The finite-carrier module turns
that information into raw fixed-Swan cardinalities, while Swan recovery turns
the local-factor relation into pairwise conductor preservation.  This file
performs the remaining record conversion to the conductor-indexed family used
by the concrete Section 17 assembly.

The only theorem-shaped input below is the fixed-Weil uniqueness statement,
which is kept as an explicit local-converse hypothesis.  No existence,
counting, or representation-theoretic result is introduced by this adapter.
-/

noncomputable def ConcreteSection17NormalizedCountWitness.toConcretePrimeSwanCountingFamily
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountWitness F W)
    (localConverse : ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂) :
    ConcreteGL3PrimeSwanCountingFamily F W := by
  classical
  let C := D.toFiniteCarrierMatchingInput localConverse
  let Q := C.toFiniteCarrierData
  refine
    { matching := GL3Matching
      counts := fun m =>
        { matching := GL3Matching
          autoFinite := Q.autoFinite m
          weilFinite := Q.weilFinite m
          left_exists := Q.left_exists m
          right_unique := fun σ hσ π₁ π₂ h₁ h₂ =>
            localConverse σ π₁ π₂ h₁ h₂
          normalized_cardinality := Q.normalized_cardinality m
          matching_swan_preserved :=
            D.matching.matching_swan_preserved }
      count_matching := fun m => rfl }

theorem ConcreteSection17NormalizedCountWitness.toConcretePrimeSwanCountingFamily_left_exists
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountWitness F W)
    (m : Nat) (π : SupercuspidalGL3 F)
    (hπ : π.swanConductor = m) :
    ∃ σ : IrreducibleWeil3 F W,
      σ.swanConductor = m ∧
        GL3Matching π σ := by
  exact D.matching.left_exists m π hπ

/-!
The following package is the direct manuscript-facing form.  It keeps the
normalized orbit witness, rather than a conclusion-shaped prime-Swan count
family, as the input.  The latter is derived by the preceding conversion.
-/

structure ConcreteSection17NormalizedCountProofData
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : GL3EpsilonTwistCompatibility twisting
  automorphicLowering : ConcreteGL3AutomorphicLoweringData F W
  normalizedCount : ConcreteSection17NormalizedCountWitness F W
  automorphic_action_agrees :
    ∀ (π : SupercuspidalGL3 F) (χ : QuasiCharacter F),
      automorphicLowering.lowering.action.act π χ =
        twisting.automorphic.act π χ
  weilLowering :
    ∀ (σ : IrreducibleWeil3 F W),
      ¬ automorphicLowering.family.weilMember σ →
        ∃ χ, PrimeToThreePositive
          (twisting.weil.act σ χ).swanConductor
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂

noncomputable def ConcreteSection17NormalizedCountProofData.toCore
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountProofData F W) :
    ConcreteGL3Section17CoreInputs F W := by
  let counts :=
    D.normalizedCount.toConcretePrimeSwanCountingFamily D.localConverse
  refine
    { twisting := D.twisting
      epsilonCompatibility := D.epsilonCompatibility
      family := D.automorphicLowering.family
      matching := GL3Matching
      matching_is_local_factor_relation := by
        intro π σ
        rfl
      primeSwanMatching := counts.automorphic_prime_swan_matching
      automorphicConductorLowering := ?_
      weilTotality := ?_
      localConverse := D.localConverse }
  · intro π hπ
    obtain ⟨χ, hχ⟩ :=
      concrete_automorphic_conductor_lowering_of_one_step
        D.automorphicLowering π hπ
    refine ⟨χ, ?_⟩
    simpa [D.automorphic_action_agrees π χ] using hχ
  · exact concrete_weil_totality_of_normalized_count_family
      D.twisting D.epsilonCompatibility D.automorphicLowering.family
      counts (by
        intro π σ
        rfl) D.weilLowering

theorem ConcreteSection17NormalizedCountProofData.concrete_GL3_bijection
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountProofData F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, GL3Matching π (e π) := by
  exact concrete_GL3_bijection_of_core_inputs D.toCore

end GL3LLC
