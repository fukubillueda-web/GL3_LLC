import GL3LLC.ConcreteGL3Interfaces
import GL3LLC.Section17PrimeSwanCounting

namespace GL3LLC

universe u v

/-! The exact analytic transport interface used by the matching relation. -/

structure ConcreteSection17EpsilonTransport
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W) where
  automorphic :
    ∀ (π : SupercuspidalGL3 F) (χ ν : QuasiCharacter F) (s : ℂ),
      (D.automorphic.act π χ).epsilonFactor ν s =
        π.epsilonFactor (quasiCharacterMul ν χ) s
  weil :
    ∀ (σ : IrreducibleWeil3 F W) (χ ν : QuasiCharacter F) (s : ℂ),
      (D.weil.act σ χ).epsilonFactor ν s =
        σ.epsilonFactor (quasiCharacterMul ν χ) s

theorem section17_matching_twist_forward
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W)
    (T : ConcreteSection17EpsilonTransport D)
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

theorem section17_matching_twist_invariant
    {F : Type u} {W : Type v} [Monoid F]
    (D : GL3TwistingData F W)
    (T : ConcreteSection17EpsilonTransport D)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (χ : QuasiCharacter F) :
    GL3Matching π σ ↔
      GL3Matching (D.automorphic.act π χ) (D.weil.act σ χ) := by
  constructor
  · exact section17_matching_twist_forward D T π σ χ
  · intro h
    have hback :
        GL3Matching
          (D.automorphic.act (D.automorphic.act π χ)
            (quasiCharacterInv χ))
          (D.weil.act (D.weil.act σ χ) (quasiCharacterInv χ)) := by
      exact section17_matching_twist_forward D T
        (D.automorphic.act π χ) (D.weil.act σ χ)
        (quasiCharacterInv χ) h
    rw [D.automorphic.act_then_inv π χ,
      D.weil.act_then_inv σ χ] at hback
    exact hback

/-! These two short transport lemmas are included locally so this worker file
does not depend on the legacy certificate modules. -/

theorem section17_matching_exists_after_twist
    {A : Type u} {G : Type v} {K : Type*} [Monoid K]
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

theorem section17_weil_totality_of_lowering
    {A : Type u} {G : Type v} {K : Type*} [Monoid K]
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
    apply section17_matching_exists_after_twist
      R aAction gAction twistInvariant
    exact prime_matching (gAction.act g χ) hχ

/-!
# Minimal manuscript-facing certificates for Section 17

This file deliberately records only the inputs which are not deductions of
the Section 17 argument.  The matching relation is the concrete local-factor
relation `GL3Matching`; the separate matching predicate and its identification
with `GL3Matching` are therefore not repeated here.

The finite-count input records the two finite normalized carriers, existence
on the automorphic side, and equality of their cardinalities.  Uniqueness on
the fixed Weil side is supplied by the cited local converse theorem, rather
than being duplicated in the counting certificate.  Conductor preservation
under matching is kept as the exact epsilon-exponent input: it cannot be
derived from the abstract epsilon transport equations alone.

Likewise, the automorphic lowering fields are precisely the one-step
certificate used by the manuscript.  The iteration, exclusion of conductor
zero, and extraction of a positive conductor prime to three are proved below.
Neither prime-Swan matching, Weil totality, nor the final bijection is a
field of the certificate.
-/

/-! ## The finite normalized carriers -/

structure ConcreteSection17NormalizedCountData
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  left_exists : ∀ (m : Nat) (π : SupercuspidalGL3 F),
    π.swanConductor = m →
      ∃ σ : IrreducibleWeil3 F W,
        σ.swanConductor = m ∧ GL3Matching π σ
  normalized_cardinality : ∀ m : Nat,
    Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m} =
      Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  matching_swan_preserved :
    ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W),
      GL3Matching π σ → σ.swanConductor = π.swanConductor

/-! ## The one-step automorphic certificate -/

def section17TwistRelated
    {X : Type u} {F : Type v} [Monoid F]
    (A : QuasiCharacterAction X F) (x y : X) : Prop :=
  ∃ χ : QuasiCharacter F, A.act x χ = y

theorem section17_exists_prime_to_three_twist
    {X : Type u} {F : Type v} [Monoid F]
    (action : QuasiCharacterAction X F)
    (conductor : X → Nat)
    (special : X → Prop)
    (special_twist : ∀ x χ, special x ↔ special (action.act x χ))
    (zero_is_special : ∀ x, conductor x = 0 → special x)
    (one_step_lowering : ∀ x, 0 < conductor x → 3 ∣ conductor x →
      ∃ χ, conductor (action.act x χ) < conductor x)
    {x : X} (hx : ¬ special x) :
    ∃ χ, PrimeToThreePositive (conductor (action.act x χ)) := by
  let R : X → X → Prop := section17TwistRelated action
  have hR : Equivalence R := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨1, action.one_act x⟩
    · intro x y hxy
      obtain ⟨χ, hχ⟩ := hxy
      refine ⟨quasiCharacterInv χ, ?_⟩
      have h := action.act_then_inv x χ
      rw [hχ] at h
      exact h
    · intro x y z hxy hyz
      obtain ⟨χ₁, h₁⟩ := hxy
      obtain ⟨χ₂, h₂⟩ := hyz
      refine ⟨quasiCharacterMul χ₁ χ₂, ?_⟩
      rw [← h₂, ← h₁, action.mul_act]
  have hspecial : ∀ {a b}, R a b → (special a ↔ special b) := by
    intro a b hab
    obtain ⟨χ, hχ⟩ := hab
    rw [← hχ]
    exact special_twist a χ
  have hlower : ∀ a, 0 < conductor a → 3 ∣ conductor a →
      ∃ b, R a b ∧ conductor b < conductor a := by
    intro a ha hdiv
    obtain ⟨χ, hχ⟩ := one_step_lowering a ha hdiv
    exact ⟨action.act a χ, ⟨χ, rfl⟩, hχ⟩
  obtain ⟨b, hab, hb⟩ := conductor_lowering_avoids_zero
    conductor R hR special hspecial zero_is_special hlower hx
  obtain ⟨χ, hχ⟩ := hab
  refine ⟨χ, ?_⟩
  simpa [hχ] using hb

structure ConcreteSection17OneStepAutomorphicData
    (F : Type u) (W : Type v) [Monoid F]
    (twisting : GL3TwistingData F W)
    (family : UnramifiedCubicFamily F W) where
  special_twist :
    ∀ (π : SupercuspidalGL3 F) (χ : QuasiCharacter F),
      family.automorphicMember π ↔
        family.automorphicMember (twisting.automorphic.act π χ)
  zero_is_special :
    ∀ (π : SupercuspidalGL3 F), π.swanConductor = 0 →
      family.automorphicMember π
  one_step_lowering :
    ∀ (π : SupercuspidalGL3 F), 0 < π.swanConductor →
      3 ∣ π.swanConductor →
        ∃ χ : QuasiCharacter F,
          (twisting.automorphic.act π χ).swanConductor < π.swanConductor

/-! ## The reduced certificate -/

structure ConcreteSection17Certificate
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : ConcreteSection17EpsilonTransport twisting
  family : UnramifiedCubicFamily F W
  counts : ConcreteSection17NormalizedCountData F W
  oneStep : ConcreteSection17OneStepAutomorphicData F W twisting family
  weilLowering :
    ∀ (σ : IrreducibleWeil3 F W), ¬ family.weilMember σ →
      ∃ χ : QuasiCharacter F,
        PrimeToThreePositive
          (twisting.weil.act σ χ).swanConductor
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂

/-! ## Finite counting: the redundant uniqueness field is derived -/

theorem ConcreteSection17Certificate.prime_swan_matching
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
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
    { left_exists := D.counts.left_exists m
      right_unique := fun σ hσ π₁ π₂ h₁ h₂ =>
        D.localConverse σ π₁ π₂ h₁ h₂
      normalized_cardinality := D.counts.normalized_cardinality m }
  exact prime_swan_matching_of_normalized_count N
    D.counts.matching_swan_preserved π hprime rfl

theorem ConcreteSection17Certificate.weil_prime_swan_matching
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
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
    { left_exists := D.counts.left_exists m
      right_unique := fun σ hσ π₁ π₂ h₁ h₂ =>
        D.localConverse σ π₁ π₂ h₁ h₂
      normalized_cardinality := D.counts.normalized_cardinality m }
  obtain ⟨π, hπm, hπuniq⟩ := normalized_prime_swan_matching_reverse N σ rfl
  refine ⟨π, hπm.2, ?_⟩
  intro π' hπ'
  have hπ'm : π'.swanConductor = m := by
    change π'.swanConductor = σ.swanConductor
    exact (D.counts.matching_swan_preserved π' σ hπ').symm
  exact hπuniq π' ⟨hπ'm, hπ'⟩

/-! ## Automorphic lowering: the one-step certificate is iterated -/

theorem ConcreteSection17Certificate.automorphic_conductor_lowering
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
    ∀ (π : SupercuspidalGL3 F),
      ¬ D.family.automorphicMember π →
        ∃ χ : QuasiCharacter F,
          PrimeToThreePositive
            (D.twisting.automorphic.act π χ).swanConductor := by
  intro π hπ
  obtain ⟨χ, hχ⟩ := section17_exists_prime_to_three_twist
    D.twisting.automorphic
    (fun π : SupercuspidalGL3 F => π.swanConductor)
    D.family.automorphicMember D.oneStep.special_twist
    D.oneStep.zero_is_special D.oneStep.one_step_lowering hπ
  exact ⟨χ, hχ⟩

/-! ## Weil totality: finite counting and Weil lowering are assembled -/

theorem ConcreteSection17Certificate.weil_totality
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17Certificate F W) :
    ∀ (σ : IrreducibleWeil3 F W),
      ∃ π : SupercuspidalGL3 F, GL3Matching π σ := by
  have htwist :
      ∀ (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
        (χ : QuasiCharacter F),
        GL3Matching π σ ↔
          GL3Matching (D.twisting.automorphic.act π χ)
            (D.twisting.weil.act σ χ) := by
    intro π σ χ
    exact section17_matching_twist_invariant D.twisting
      D.epsilonCompatibility π σ χ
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
  · exact D.weilLowering

end GL3LLC
