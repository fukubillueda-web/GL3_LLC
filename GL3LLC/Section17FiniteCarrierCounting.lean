import GL3LLC.Section17SwanRecovery
import GL3LLC.Section17NormalizedCountAdapter

/-!
# Finite-carrier counting for Section 17

This file isolates the elementary counting bridge used by the normalized
Section 17 certificate.  An explicit equivalence of the two fixed-Swan finite
carriers gives equality of their cardinalities.  The equivalence itself, its
construction, and all local representation-theoretic input remain explicit
data; no existence theorem is hidden in this adapter.
-/

namespace GL3LLC

universe u v

structure ConcreteSection17FiniteCarrierData
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  carrierEquiv : ∀ m : Nat,
    Equiv
      {π : SupercuspidalGL3 F // π.swanConductor = m}
      {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  left_exists : ∀ (m : Nat) (π : SupercuspidalGL3 F),
    π.swanConductor = m →
      ∃ σ : IrreducibleWeil3 F W,
        σ.swanConductor = m ∧ GL3Matching π σ
  exponent : EpsilonExponentSwanInput
    (SupercuspidalGL3 F) (IrreducibleWeil3 F W) ℂ
    (fun π => π.swanConductor) (fun σ => σ.swanConductor) GL3Matching

/-!
The manuscript's finite-carrier construction is often presented as an
equivalence of the two fixed-Swan carriers.  The equivalence itself is not a
new premise: once the finite carrier instances, matching existence, fixed
Weil-side uniqueness, and the cardinality equality have been established, it
is the elementary finite-matching argument.  This record keeps those four
lower-level obligations visible and lets the constructor below supply the
equivalence without importing any representation-theoretic conclusion.
-/
structure ConcreteSection17FiniteCarrierMatchingInput
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  left_exists : ∀ (m : Nat) (π : SupercuspidalGL3 F),
    π.swanConductor = m →
      ∃ σ : IrreducibleWeil3 F W,
        σ.swanConductor = m ∧ GL3Matching π σ
  right_unique : ∀ (m : Nat) (σ : IrreducibleWeil3 F W),
    σ.swanConductor = m →
      ∀ (π₁ π₂ : SupercuspidalGL3 F),
        GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂
  normalized_cardinality : ∀ m : Nat,
    Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m} =
      Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  exponent : EpsilonExponentSwanInput
    (SupercuspidalGL3 F) (IrreducibleWeil3 F W) ℂ
    (fun π => π.swanConductor) (fun σ => σ.swanConductor) GL3Matching

/-!
The epsilon-exponent record can itself be built from the explicit recovery
function in `ConcreteSection17MatchingWitness`.  This is an adapter, not a
representation-theoretic theorem: the only matching step is the equality of
the two full epsilon-factor functions already present in `GL3Matching`.
-/
noncomputable def ConcreteSection17MatchingWitness.toEpsilonExponentSwanInput
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17MatchingWitness F W) :
    EpsilonExponentSwanInput
      (SupercuspidalGL3 F) (IrreducibleWeil3 F W) ℂ
      (fun π => π.swanConductor) (fun σ => σ.swanConductor) GL3Matching :=
  { code := fun n => (n : ℂ)
    code_injective := by
      intro n₁ n₂ h
      change (n₁ : ℂ) = (n₂ : ℂ) at h
      exact_mod_cast h
    automorphic_observable := fun π => (D.recoverSwan π.epsilonFactor : ℂ)
    weil_observable := fun σ => (D.recoverSwan σ.epsilonFactor : ℂ)
    automorphic_code := by
      intro π
      exact_mod_cast D.automorphic_recovery π
    weil_code := by
      intro σ
      exact_mod_cast D.weil_recovery σ
    matching_observable := by
      intro π σ hmatch
      have heps : π.epsilonFactor = σ.epsilonFactor := by
        funext χ s
        exact hmatch.2 χ s
      exact congrArg (fun n : Nat => (n : ℂ))
        (congrArg D.recoverSwan heps) }

theorem ConcreteSection17MatchingWitness.toEpsilonExponentSwanInput_swan_preserved
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17MatchingWitness F W)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (hmatch : GL3Matching π σ) :
    σ.swanConductor = π.swanConductor := by
  exact swan_eq_of_epsilon_exponent
    D.toEpsilonExponentSwanInput hmatch

noncomputable def ConcreteSection17NormalizedCountWitness.toFiniteCarrierMatchingInput
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountWitness F W)
    (localConverse : ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂) :
    ConcreteSection17FiniteCarrierMatchingInput F W :=
  { autoFinite := D.autoFinite
    weilFinite := D.weilFinite
    left_exists := D.matching.left_exists
    right_unique := fun m σ hσ π₁ π₂ h₁ h₂ =>
      localConverse σ π₁ π₂ h₁ h₂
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
    exponent := D.matching.toEpsilonExponentSwanInput }

theorem ConcreteSection17NormalizedCountWitness.toFiniteCarrierMatchingInput_left_exists
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountWitness F W)
    (m : Nat) (π : SupercuspidalGL3 F) (hπ : π.swanConductor = m) :
    ∃ σ : IrreducibleWeil3 F W,
      σ.swanConductor = m ∧ GL3Matching π σ :=
  D.matching.left_exists m π hπ

noncomputable def ConcreteSection17FiniteCarrierMatchingInput.toFiniteCarrierData
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17FiniteCarrierMatchingInput F W) :
    ConcreteSection17FiniteCarrierData F W :=
  { autoFinite := D.autoFinite
    weilFinite := D.weilFinite
    carrierEquiv := fun m => by
      letI := D.autoFinite m
      letI := D.weilFinite m
      exact (finite_matching_equiv
        (A := {π : SupercuspidalGL3 F // π.swanConductor = m})
        (G := {σ : IrreducibleWeil3 F W // σ.swanConductor = m})
        (fun (π : {π : SupercuspidalGL3 F // π.swanConductor = m})
            (σ : {σ : IrreducibleWeil3 F W // σ.swanConductor = m}) =>
          GL3Matching π.1 σ.1)
        (by
          intro π
          obtain ⟨σ, hσ, hmatch⟩ := D.left_exists m π.1 π.2
          exact ⟨⟨σ, hσ⟩, hmatch⟩)
        (by
          intro σ π₁ π₂ h₁ h₂
          apply Subtype.ext
          exact D.right_unique m σ.1 σ.2 π₁.1 π₂.1 h₁ h₂)
        (D.normalized_cardinality m)).choose
    left_exists := D.left_exists
    exponent := D.exponent }

theorem ConcreteSection17FiniteCarrierMatchingInput.toFiniteCarrierData_left_exists
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17FiniteCarrierMatchingInput F W) (m : Nat)
    (π : SupercuspidalGL3 F) (hπ : π.swanConductor = m) :
    ∃ σ : IrreducibleWeil3 F W,
      σ.swanConductor = m ∧ GL3Matching π σ :=
  D.left_exists m π hπ

theorem ConcreteSection17FiniteCarrierData.normalized_cardinality
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17FiniteCarrierData F W) (m : Nat) :
    @Fintype.card
        {π : SupercuspidalGL3 F // π.swanConductor = m} (D.autoFinite m) =
      @Fintype.card
        {σ : IrreducibleWeil3 F W // σ.swanConductor = m} (D.weilFinite m) := by
  letI := D.autoFinite m
  letI := D.weilFinite m
  exact Fintype.card_congr (D.carrierEquiv m)

noncomputable def ConcreteSection17FiniteCarrierData.toNormalizedCountCoreData
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17FiniteCarrierData F W) :
    ConcreteSection17NormalizedCountCoreData F W :=
  { autoFinite := D.autoFinite
    weilFinite := D.weilFinite
    left_exists := D.left_exists
    normalized_cardinality := fun m =>
      ConcreteSection17FiniteCarrierData.normalized_cardinality D m
    exponent := D.exponent }

end GL3LLC
