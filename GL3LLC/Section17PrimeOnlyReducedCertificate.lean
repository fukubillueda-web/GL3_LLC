import GL3LLC.Section17ReducedCertificateAdapter
import GL3LLC.ConcreteGL3Section17Core

namespace GL3LLC

universe u v

/--
The actual pre-Section-17 construction input.

A matching Weil parameter is required only for positive Swan conductor prime
to three, exactly the range constructed in Parts II--III of the manuscript.
Swan preservation for an arbitrary matching pair is derived separately from
objectwise recovery from the full twisted epsilon-factor function.
-/
structure ConcreteSection17PrimeMatchingWitness
    (F : Type u) (W : Type v) [Monoid F] where
  parameter :
    ∀ (π : SupercuspidalGL3 F),
      PrimeToThreePositive π.swanConductor →
        IrreducibleWeil3 F W
  parameter_matching :
    ∀ (π : SupercuspidalGL3 F)
      (hπ : PrimeToThreePositive π.swanConductor),
      GL3Matching π (parameter π hπ)
  recoverSwan : (QuasiCharacter F → ℂ → ℂ) → Nat
  automorphic_recovery :
    ∀ π : SupercuspidalGL3 F,
      recoverSwan π.epsilonFactor = π.swanConductor
  weil_recovery :
    ∀ σ : IrreducibleWeil3 F W,
      recoverSwan σ.epsilonFactor = σ.swanConductor

namespace ConcreteSection17PrimeMatchingWitness

variable {F : Type u} {W : Type v} [Monoid F]

theorem matching_swan_preserved
    (D : ConcreteSection17PrimeMatchingWitness F W)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (h : GL3Matching π σ) :
    σ.swanConductor = π.swanConductor := by
  have heps : π.epsilonFactor = σ.epsilonFactor := by
    funext χ z
    exact h.2 χ z
  calc
    σ.swanConductor = D.recoverSwan σ.epsilonFactor :=
      (D.weil_recovery σ).symm
    _ = D.recoverSwan π.epsilonFactor := by rw [heps]
    _ = π.swanConductor := D.automorphic_recovery π

theorem left_exists_at_prime
    (D : ConcreteSection17PrimeMatchingWitness F W)
    (m : Nat) (hm : PrimeToThreePositive m)
    (π : SupercuspidalGL3 F) (hπm : π.swanConductor = m) :
    ∃ σ : IrreducibleWeil3 F W,
      σ.swanConductor = m ∧ GL3Matching π σ := by
  have hπ : PrimeToThreePositive π.swanConductor := by
    simpa [hπm] using hm
  let σ := D.parameter π hπ
  refine ⟨σ, ?_, D.parameter_matching π hπ⟩
  rw [D.matching_swan_preserved π σ (D.parameter_matching π hπ), hπm]

end ConcreteSection17PrimeMatchingWitness

/--
Normalized finite-count data with prime-Swan existence only.

No all-conductor matching existence and no cardinality equality is assumed.
The latter is derived from the two determinant-normalized orbit presentations
and their Fourier/counting equivalence.
-/
structure ConcreteSection17PrimeCountWitness
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  matching : ConcreteSection17PrimeMatchingWitness F W

  AutomorphicOrbit : Nat → Type (max u v)
  WeilOrbit : Nat → Type (max u v)

  automorphicNormalization : ∀ m : Nat,
    DeterminantNormalizedRepresentatives.{max u v, u, max u v}
      (AutomorphicOrbit m)
      {π : SupercuspidalGL3 F // π.swanConductor = m}

  weilNormalization : ∀ m : Nat,
    DeterminantNormalizedRepresentatives.{max u v, max u v, max u v}
      (WeilOrbit m)
      {σ : IrreducibleWeil3 F W // σ.swanConductor = m}

  orbitComparison : ∀ m : Nat,
    LocalFourierOrbitEquivalence (WeilOrbit m) (AutomorphicOrbit m)

namespace ConcreteSection17PrimeCountWitness

variable {F : Type u} {W : Type v} [Monoid F]

theorem normalized_cardinality
    (D : ConcreteSection17PrimeCountWitness F W) (m : Nat) :
    @Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m}
        (D.automorphicNormalization m).normalized_fintype =
      @Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
        (D.weilNormalization m).normalized_fintype := by
  exact
    (normalized_count_of_fourier_orbit_equivalence
      (D.orbitComparison m)
      (D.weilNormalization m)
      (D.automorphicNormalization m)).symm

end ConcreteSection17PrimeCountWitness

/--
Section 17 input with no all-conductor existence assumption.

The explicit construction is present only in the prime-Swan range.  Counting
gives prime-Swan bijectivity; the already-formalized lowering and twist
arguments propagate it to all conductors.
-/
structure ConcreteSection17PrimeOnlyCertificate
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : ConcreteSection17EpsilonTransport twisting
  family : UnramifiedCubicFamily F W
  counts : ConcreteSection17PrimeCountWitness F W
  lowering : ConcreteSection17LoweringWitness F W twisting family
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂

namespace ConcreteSection17PrimeOnlyCertificate

variable {F : Type u} {W : Type v} [Monoid F]

theorem prime_swan_matching
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
    ∀ (π : SupercuspidalGL3 F),
      PrimeToThreePositive π.swanConductor →
        ∃! (σ : IrreducibleWeil3 F W), GL3Matching π σ := by
  intro π hprime
  let m := π.swanConductor
  letI := D.counts.autoFinite m
  letI := D.counts.weilFinite m
  let N : NormalizedPrimeSwanCountingData
      GL3Matching
      (fun π : SupercuspidalGL3 F => π.swanConductor)
      (fun σ : IrreducibleWeil3 F W => σ.swanConductor) m :=
    { left_exists := by
        intro π' hπ'm
        exact D.counts.matching.left_exists_at_prime m hprime π' hπ'm
      right_unique := by
        intro σ _ π₁ π₂ h₁ h₂
        exact D.localConverse σ π₁ π₂ h₁ h₂
      normalized_cardinality := by
        have h := D.counts.normalized_cardinality m
        let A := {π : SupercuspidalGL3 F // π.swanConductor = m}
        let B := {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
        have hauto :
            @Fintype.card A (D.counts.autoFinite m) =
              @Fintype.card A
                (D.counts.automorphicNormalization m).normalized_fintype := by
          exact @Fintype.card_congr A A
            (D.counts.autoFinite m)
            (D.counts.automorphicNormalization m).normalized_fintype
            (Equiv.refl A)
        have hweil :
            @Fintype.card B (D.counts.weilFinite m) =
              @Fintype.card B
                (D.counts.weilNormalization m).normalized_fintype := by
          exact @Fintype.card_congr B B
            (D.counts.weilFinite m)
            (D.counts.weilNormalization m).normalized_fintype
            (Equiv.refl B)
        exact hauto.trans (h.trans hweil.symm) }
  exact prime_swan_matching_of_normalized_count N
    D.counts.matching.matching_swan_preserved π hprime rfl

theorem weil_prime_swan_matching
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
    ∀ (σ : IrreducibleWeil3 F W),
      PrimeToThreePositive σ.swanConductor →
        ∃! (π : SupercuspidalGL3 F), GL3Matching π σ := by
  intro σ hprime
  let m := σ.swanConductor
  letI := D.counts.autoFinite m
  letI := D.counts.weilFinite m
  let N : NormalizedPrimeSwanCountingData
      GL3Matching
      (fun π : SupercuspidalGL3 F => π.swanConductor)
      (fun σ : IrreducibleWeil3 F W => σ.swanConductor) m :=
    { left_exists := by
        intro π hπm
        exact D.counts.matching.left_exists_at_prime m hprime π hπm
      right_unique := by
        intro σ' _ π₁ π₂ h₁ h₂
        exact D.localConverse σ' π₁ π₂ h₁ h₂
      normalized_cardinality := by
        have h := D.counts.normalized_cardinality m
        let A := {π : SupercuspidalGL3 F // π.swanConductor = m}
        let B := {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
        have hauto :
            @Fintype.card A (D.counts.autoFinite m) =
              @Fintype.card A
                (D.counts.automorphicNormalization m).normalized_fintype := by
          exact @Fintype.card_congr A A
            (D.counts.autoFinite m)
            (D.counts.automorphicNormalization m).normalized_fintype
            (Equiv.refl A)
        have hweil :
            @Fintype.card B (D.counts.weilFinite m) =
              @Fintype.card B
                (D.counts.weilNormalization m).normalized_fintype := by
          exact @Fintype.card_congr B B
            (D.counts.weilFinite m)
            (D.counts.weilNormalization m).normalized_fintype
            (Equiv.refl B)
        exact hauto.trans (h.trans hweil.symm) }
  obtain ⟨π, hπ, huniq⟩ :=
    normalized_prime_swan_matching_reverse N σ rfl
  refine ⟨π, hπ.2, ?_⟩
  intro π' hπ'
  have hπ'm : π'.swanConductor = m := by
    change π'.swanConductor = σ.swanConductor
    exact
      (D.counts.matching.matching_swan_preserved π' σ hπ').symm
  exact huniq π' ⟨hπ'm, hπ'⟩

theorem automorphic_conductor_lowering
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
    ∀ (π : SupercuspidalGL3 F),
      ¬ D.family.automorphicMember π →
        ∃ χ : QuasiCharacter F,
          PrimeToThreePositive
            (D.twisting.automorphic.act π χ).swanConductor := by
  intro π hπ
  exact section17_exists_prime_to_three_twist
    D.twisting.automorphic
    (fun π : SupercuspidalGL3 F => π.swanConductor)
    D.family.automorphicMember
    D.lowering.automorphic_special_twist
    D.lowering.automorphic_zero_is_special
    D.lowering.automorphic_one_step
    hπ

theorem weil_totality
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
    ∀ σ : IrreducibleWeil3 F W,
      ∃ π : SupercuspidalGL3 F, GL3Matching π σ := by
  have htwist :
      ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
        (χ : QuasiCharacter F),
        GL3Matching π σ ↔
          GL3Matching (D.twisting.automorphic.act π χ)
            (D.twisting.weil.act σ χ) := by
    intro π σ χ
    exact section17_matching_twist_invariant
      D.twisting D.epsilonCompatibility π σ χ
  apply section17_weil_totality_of_lowering
    GL3Matching D.twisting.automorphic D.twisting.weil
      (fun σ : IrreducibleWeil3 F W => σ.swanConductor)
      D.family.weilMember htwist
  · intro σ hσ
    obtain ⟨π, hπ⟩ := D.family.weilPairing σ hσ
    exact ⟨π, hπ.1⟩
  · intro σ hσ
    obtain ⟨π, hπ, _⟩ := D.weil_prime_swan_matching σ hσ
    exact ⟨π, hπ⟩
  · exact D.lowering.weil_lowering

noncomputable def toCore
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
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

theorem concrete_GL3_bijection_of_prime_only_certificate
    (D : ConcreteSection17PrimeOnlyCertificate F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, GL3Matching π (e π) := by
  exact concrete_GL3_bijection_of_core_inputs D.toCore

end ConcreteSection17PrimeOnlyCertificate

end GL3LLC
