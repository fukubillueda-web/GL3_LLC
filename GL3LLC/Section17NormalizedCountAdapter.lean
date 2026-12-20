import GL3LLC.ConcreteSection17Certificates
import GL3LLC.Section17NormalizedCountCompletion

namespace GL3LLC

universe u v


/--
Constructive matching and conductor-recovery input.

The explicit parameter map is the output of the preceding local construction.
Swan preservation is not assumed pairwise: it is derived because the Swan
conductor is recovered objectwise from the full twisted epsilon-factor
function, while GL3Matching identifies those functions.
-/
structure ConcreteSection17MatchingWitness
    (F : Type u) (W : Type v) [Monoid F] where
  parameter : SupercuspidalGL3 F → IrreducibleWeil3 F W
  parameter_matching : ∀ π, GL3Matching π (parameter π)
  recoverSwan : (QuasiCharacter F → ℂ → ℂ) → Nat
  automorphic_recovery :
    ∀ π : SupercuspidalGL3 F, recoverSwan π.epsilonFactor = π.swanConductor
  weil_recovery :
    ∀ σ : IrreducibleWeil3 F W, recoverSwan σ.epsilonFactor = σ.swanConductor

namespace ConcreteSection17MatchingWitness

variable {F : Type u} {W : Type v} [Monoid F]

theorem matching_swan_preserved
    (D : ConcreteSection17MatchingWitness F W)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (h : GL3Matching π σ) :
    σ.swanConductor = π.swanConductor := by
  have heps : π.epsilonFactor = σ.epsilonFactor := by
    funext χ z
    exact h.2 χ z
  calc
    σ.swanConductor = D.recoverSwan σ.epsilonFactor := (D.weil_recovery σ).symm
    _ = D.recoverSwan π.epsilonFactor := by rw [heps]
    _ = π.swanConductor := D.automorphic_recovery π

theorem left_exists
    (D : ConcreteSection17MatchingWitness F W)
    (m : Nat) (π : SupercuspidalGL3 F) (hπ : π.swanConductor = m) :
    ∃ σ : IrreducibleWeil3 F W,
      σ.swanConductor = m ∧ GL3Matching π σ := by
  refine ⟨D.parameter π, ?_, D.parameter_matching π⟩
  rw [D.matching_swan_preserved π (D.parameter π) (D.parameter_matching π)]
  exact hπ

end ConcreteSection17MatchingWitness

/--
Lower-level Section 17 normalized-count data.

Unlike `ConcreteSection17NormalizedCountData`, this structure does not assume
the desired cardinality equality.  Instead it records the determinant-normalized
orbit presentations on the two sides and the orbit equivalence supplied by the
manuscript's Fourier/counting argument.  The equality is derived below.
-/
structure ConcreteSection17NormalizedCountWitness
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  matching : ConcreteSection17MatchingWitness F W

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

namespace ConcreteSection17NormalizedCountWitness

variable {F : Type u} {W : Type v} [Monoid F]

theorem normalized_cardinality
    (D : ConcreteSection17NormalizedCountWitness F W) (m : Nat) :
    @Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m}
        (D.automorphicNormalization m).normalized_fintype =
      @Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
        (D.weilNormalization m).normalized_fintype := by
  exact
    (normalized_count_of_fourier_orbit_equivalence
      (D.orbitComparison m)
      (D.weilNormalization m)
      (D.automorphicNormalization m)).symm

noncomputable def toNormalizedCountData
    (D : ConcreteSection17NormalizedCountWitness F W) :
    ConcreteSection17NormalizedCountData F W := by
  classical
  exact
    { autoFinite := D.autoFinite
      weilFinite := D.weilFinite
      left_exists := D.matching.left_exists
      normalized_cardinality := fun m => by
        let A := {π : SupercuspidalGL3 F // π.swanConductor = m}
        let B := {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
        have hauto :
            @Fintype.card A (D.autoFinite m) =
              @Fintype.card A (D.automorphicNormalization m).normalized_fintype := by
          exact @Fintype.card_congr A A
            (D.autoFinite m)
            (D.automorphicNormalization m).normalized_fintype
            (Equiv.refl A)
        have hweil :
            @Fintype.card B (D.weilFinite m) =
              @Fintype.card B (D.weilNormalization m).normalized_fintype := by
          exact @Fintype.card_congr B B
            (D.weilFinite m)
            (D.weilNormalization m).normalized_fintype
            (Equiv.refl B)
        exact hauto.trans ((D.normalized_cardinality m).trans hweil.symm)
      matching_swan_preserved := D.matching.matching_swan_preserved }

end ConcreteSection17NormalizedCountWitness

end GL3LLC
