import GL3LLC.ConcreteGL3Section17Core
import GL3LLC.ConcreteGL3WeilTotality
import GL3LLC.ConcreteSection17Certificates

namespace GL3LLC

universe u v

/-!
# Concrete Section 17 assembly from proved counting and lowering adapters

The final concrete interface should not ask separately for the two
manuscript-level conclusions which are already derived in the project.  The
normalized finite-count family supplies prime-Swan matching in both
directions, and the explicit Weil lowering certificate plus the same family
supplies Weil-side totality.  This file assembles those proved adapters into
the reduced Section 17 input.  The remaining representation-theoretic
certificates (the finite normalized carriers/counts, one-step lowering,
local converse, and analytic twist transport) stay visible as fields.
-/

structure ConcreteGL3Section17ProofData
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : GL3EpsilonTwistCompatibility twisting
  automorphicLowering : ConcreteGL3AutomorphicLoweringData F W
  counts : ConcreteGL3PrimeSwanCountingFamily F W
  automorphic_action_agrees :
    ∀ (π : SupercuspidalGL3 F) (χ : QuasiCharacter F),
      automorphicLowering.lowering.action.act π χ =
        twisting.automorphic.act π χ
  matching_is_local_factor_relation :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      counts.matching π σ ↔ GL3Matching π σ
  weilLowering :
    ∀ (σ : IrreducibleWeil3 F W),
      ¬ automorphicLowering.family.weilMember σ →
        ∃ χ, PrimeToThreePositive
          (twisting.weil.act σ χ).swanConductor
  localConverse :
      ∀ (σ : IrreducibleWeil3 F W) (π₁ π₂ : SupercuspidalGL3 F),
      counts.matching π₁ σ → counts.matching π₂ σ → π₁ = π₂

/-! Worker 32's certificate uses the concrete matching relation directly and
derives the prime-Swan, automorphic-lowering, and Weil-totality conclusions.
This adapter exposes exactly the same data through the older core interface;
it is only a record conversion, and does not turn any of the certificate's
remaining local-representation fields into a theorem. -/

noncomputable def ConcreteSection17Certificate.toCoreInputs
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
    ConcreteGL3Section17CoreInputs F W :=
  { twisting := D.twisting
    epsilonCompatibility :=
      { automorphic := D.epsilonCompatibility.automorphic
        weil := D.epsilonCompatibility.weil }
    family := D.family
    matching := GL3Matching
    matching_is_local_factor_relation := by
      intro π σ
      rfl
    primeSwanMatching := D.prime_swan_matching
    automorphicConductorLowering := D.automorphic_conductor_lowering
    weilTotality := D.weil_totality
    localConverse := D.localConverse }

theorem concrete_GL3_bijection_of_certificate
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, GL3Matching π (e π) := by
  exact concrete_GL3_bijection_of_core_inputs D.toCoreInputs

noncomputable def ConcreteGL3Section17ProofData.toCore
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3Section17ProofData F W) :
    ConcreteGL3Section17CoreInputs F W :=
  { twisting := D.twisting
    epsilonCompatibility := D.epsilonCompatibility
    family := D.automorphicLowering.family
    matching := D.counts.matching
    matching_is_local_factor_relation := D.matching_is_local_factor_relation
    primeSwanMatching := D.counts.automorphic_prime_swan_matching
    automorphicConductorLowering := by
      intro π hπ
      obtain ⟨χ, hχ⟩ :=
        concrete_automorphic_conductor_lowering_of_one_step
          D.automorphicLowering π hπ
      refine ⟨χ, ?_⟩
      simpa [D.automorphic_action_agrees π χ] using hχ
    weilTotality :=
      concrete_weil_totality_of_normalized_count_family
        D.twisting D.epsilonCompatibility D.automorphicLowering.family
        D.counts D.matching_is_local_factor_relation D.weilLowering
    localConverse := D.localConverse }

theorem concrete_GL3_bijection_of_proved_section17_data
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3Section17ProofData F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, D.counts.matching π (e π) := by
  exact concrete_GL3_bijection_of_core_inputs D.toCore

end GL3LLC
