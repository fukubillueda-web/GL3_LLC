import GL3LLC.Section17WeilTotalityAssembly
import GL3LLC.Section17PrimeSwanCounting
import GL3LLC.ConcreteGL3Section17Compatibility

/-!
# Concrete Weil-side totality adapter

This file specializes the abstract Weil-side transport to the concrete GL3
carriers.  It exposes the manuscript's actual premises—special-family
pairing, prime-Swan existence, and Weil conductor lowering—and derives the
totality conclusion.  The conclusion is not retained as an independent
interface field.
-/

namespace GL3LLC

universe u v

structure ConcreteGL3WeilTotalityData
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : GL3EpsilonTwistCompatibility twisting
  family : UnramifiedCubicFamily F W
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  matching_is_local_factor_relation :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      matching π σ ↔ GL3Matching π σ
  primeMatching :
    ∀ (σ : IrreducibleWeil3 F W),
      PrimeToThreePositive σ.swanConductor → ∃ π, matching π σ
  weilLowering :
    ∀ (σ : IrreducibleWeil3 F W), ¬ family.weilMember σ →
      ∃ χ, PrimeToThreePositive
        (twisting.weil.act σ χ).swanConductor

theorem concrete_weil_totality_of_lowering
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3WeilTotalityData F W) :
    ∀ σ : IrreducibleWeil3 F W, ∃ π, D.matching π σ := by
  have htwist :
      ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
        (χ : QuasiCharacter F),
        D.matching π σ ↔
          D.matching (D.twisting.automorphic.act π χ)
            (D.twisting.weil.act σ χ) := by
    intro π σ χ
    exact matching_twist_invariant_of_local_factor_data D.twisting
      { matching := D.matching
        matching_iff := D.matching_is_local_factor_relation
        epsilon := D.epsilonCompatibility } π σ χ
  apply weil_totality_of_lowering
    D.matching D.twisting.automorphic D.twisting.weil
      (fun σ => σ.swanConductor) D.family.weilMember htwist
  · intro σ hσ
    obtain ⟨π, hπ⟩ := D.family.weilPairing σ hσ
    exact ⟨π, (D.matching_is_local_factor_relation π σ).2 hπ.1⟩
  · intro σ hσ
    obtain ⟨π, hπ⟩ := D.primeMatching σ hσ
    exact ⟨π, hπ⟩
  · exact D.weilLowering

/-! ## Automorphic conductor lowering -/

structure ConcreteGL3AutomorphicLoweringData
    (F : Type u) (W : Type v) [Monoid F] where
  lowering : OneStepConductorLoweringData
    (X := SupercuspidalGL3 F) (K := F)
  family : UnramifiedCubicFamily F W
  conductor_eq :
    ∀ (π : SupercuspidalGL3 F), lowering.conductor π = π.swanConductor
  special_iff :
    ∀ (π : SupercuspidalGL3 F),
      lowering.special π ↔ family.automorphicMember π

theorem concrete_automorphic_conductor_lowering_of_one_step
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3AutomorphicLoweringData F W) :
    ∀ (π : SupercuspidalGL3 F),
      ¬ D.family.automorphicMember π →
        ∃ χ, PrimeToThreePositive
          (D.lowering.action.act π χ).swanConductor := by
  intro π hπ
  have hspecial : ¬ D.lowering.special π := by
    intro hs
    exact hπ ((D.special_iff π).1 hs)
  obtain ⟨χ, hχ⟩ := exists_prime_to_three_twist_of_one_step
    D.lowering hspecial
  refine ⟨χ, ?_⟩
  simpa [D.conductor_eq] using hχ

/-! ## Concrete normalized prime-Swan counting -/

structure ConcreteGL3PrimeSwanCountingData
    (F : Type u) (W : Type v) [Monoid F] (m : Nat) where
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  autoFinite : Fintype
    {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : Fintype
    {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  left_exists : ∀ π, π.swanConductor = m →
    ∃ σ, σ.swanConductor = m ∧ matching π σ
  right_unique : ∀ σ, σ.swanConductor = m →
    ∀ π₁ π₂, matching π₁ σ → matching π₂ σ → π₁ = π₂
  normalized_cardinality :
    Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m} =
      Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  matching_swan_preserved :
    ∀ π σ, matching π σ → σ.swanConductor = π.swanConductor

theorem concrete_prime_swan_matching_of_normalized_count
    {F : Type u} {W : Type v} [Monoid F] {m : Nat}
    (D : ConcreteGL3PrimeSwanCountingData F W m) :
    ∀ π, PrimeToThreePositive π.swanConductor →
      π.swanConductor = m → ∃! σ, D.matching π σ := by
  letI := D.autoFinite
  letI := D.weilFinite
  let N : NormalizedPrimeSwanCountingData
      D.matching
      (fun π : SupercuspidalGL3 F => π.swanConductor)
      (fun σ : IrreducibleWeil3 F W => σ.swanConductor) m :=
    { left_exists := D.left_exists
      right_unique := D.right_unique
      normalized_cardinality := D.normalized_cardinality }
  exact prime_swan_matching_of_normalized_count N
    D.matching_swan_preserved

/- The reverse finite-count direction is useful on the Weil side of Section
   17.  It is derived from the same concrete data, rather than being added as
   a second prime-Swan input. -/
theorem concrete_prime_swan_matching_reverse_of_normalized_count
    {F : Type u} {W : Type v} [Monoid F] {m : Nat}
    (D : ConcreteGL3PrimeSwanCountingData F W m) :
    ∀ σ, PrimeToThreePositive σ.swanConductor →
      σ.swanConductor = m → ∃! π, D.matching π σ := by
  letI := D.autoFinite
  letI := D.weilFinite
  let N : NormalizedPrimeSwanCountingData
      D.matching
      (fun π : SupercuspidalGL3 F => π.swanConductor)
      (fun σ : IrreducibleWeil3 F W => σ.swanConductor) m :=
    { left_exists := D.left_exists
      right_unique := D.right_unique
      normalized_cardinality := D.normalized_cardinality }
  intro σ hprime hσ
  obtain ⟨π, hπm, hπuniq⟩ := normalized_prime_swan_matching_reverse N σ hσ
  refine ⟨π, hπm.2, ?_⟩
  intro π' hπ'
  have hπ'm : π'.swanConductor = m := by
    rw [← D.matching_swan_preserved π' σ hπ', hσ]
  exact hπuniq π' ⟨hπ'm, hπ'⟩

/- A conductor-indexed family packages the normalized finite counts without
   duplicating the matching relation at each conductor.  The equality field
   is explicit so that no coercion or definitional identification is hidden. -/
structure ConcreteGL3PrimeSwanCountingFamily
    (F : Type u) (W : Type v) [Monoid F] where
  matching : SupercuspidalGL3 F → IrreducibleWeil3 F W → Prop
  counts : ∀ m : Nat, ConcreteGL3PrimeSwanCountingData F W m
  count_matching : ∀ m, (counts m).matching = matching

theorem ConcreteGL3PrimeSwanCountingFamily.automorphic_prime_swan_matching
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3PrimeSwanCountingFamily F W) :
    ∀ π, PrimeToThreePositive π.swanConductor →
      ∃! σ, D.matching π σ := by
  intro π hprime
  have h := concrete_prime_swan_matching_of_normalized_count
    (D.counts π.swanConductor) π hprime rfl
  rw [D.count_matching π.swanConductor] at h
  exact h

theorem ConcreteGL3PrimeSwanCountingFamily.weil_prime_swan_matching
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteGL3PrimeSwanCountingFamily F W) :
    ∀ σ, PrimeToThreePositive σ.swanConductor →
      ∃! π, D.matching π σ := by
  intro σ hprime
  have h := concrete_prime_swan_matching_reverse_of_normalized_count
    (D.counts σ.swanConductor) σ hprime rfl
  rw [D.count_matching σ.swanConductor] at h
  exact h

/- This is the Section 17 Weil-totality glue with the finite-count proof
   exposed.  It derives totality from the special-family pairing, the
   conductor-indexed normalized counts, and the explicit Weil lowering input. -/
theorem concrete_weil_totality_of_normalized_count_family
    {F : Type u} {W : Type v} [Monoid F]
    (twisting : GL3TwistingData F W)
    (epsilonCompatibility : GL3EpsilonTwistCompatibility twisting)
    (family : UnramifiedCubicFamily F W)
    (counts : ConcreteGL3PrimeSwanCountingFamily F W)
    (matching_is_local_factor_relation :
      ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
        counts.matching π σ ↔ GL3Matching π σ)
    (weilLowering :
      ∀ (σ : IrreducibleWeil3 F W), ¬ family.weilMember σ →
        ∃ χ, PrimeToThreePositive
          (twisting.weil.act σ χ).swanConductor) :
    ∀ σ, ∃ π, counts.matching π σ := by
  have htwist :
      ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
        (χ : QuasiCharacter F),
        counts.matching π σ ↔
          counts.matching (twisting.automorphic.act π χ)
            (twisting.weil.act σ χ) := by
    intro π σ χ
    exact matching_twist_invariant_of_local_factor_data twisting
      { matching := counts.matching
        matching_iff := matching_is_local_factor_relation
        epsilon := epsilonCompatibility } π σ χ
  apply weil_totality_of_lowering
    counts.matching twisting.automorphic twisting.weil
      (fun σ => σ.swanConductor) family.weilMember htwist
  · intro σ hσ
    obtain ⟨π, hπ⟩ := family.weilPairing σ hσ
    exact ⟨π, (matching_is_local_factor_relation π σ).2 hπ.1⟩
  · intro σ hσ
    obtain ⟨π, hπ, _⟩ := counts.weil_prime_swan_matching σ hσ
    exact ⟨π, hπ⟩
  · exact weilLowering

end GL3LLC
