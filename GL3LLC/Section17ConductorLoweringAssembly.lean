import GL3LLC.ConcreteGL3Section17Core

/-!
# Explicit Section 17 conductor-lowering assembly

The manuscript's Lemma `lem:automorphic-conductor-lowering` has two logically
different parts.  The representation-theoretic one-step twist construction is
an input, while the iteration, exclusion of conductor zero, and extraction of
a positive conductor prime to three are elementary.  This file proves the
latter from an explicit one-step certificate.  It does not package the final
conductor-lowering conclusion as a cited theorem.

The one-step field is intended to be supplied by the manuscript proof using
the simple-character/deep-restriction calculation in
`references/GL3_local.tex`, Lemma `lem:automorphic-conductor-lowering`,
especially the paragraph citing Bus14, Section 6.5.  The theorem below
contains no representation-theoretic conclusion beyond that supplied field.
-/

namespace GL3LLC

universe u v

section

variable {X : Type u} {K : Type v} [Monoid K]

structure OneStepConductorLoweringData where
  action : QuasiCharacterAction X K
  conductor : X → Nat
  special : X → Prop
  special_twist : ∀ x χ,
    special x ↔ special (action.act x χ)
  zero_is_special : ∀ x, conductor x = 0 → special x
  one_step_lowering : ∀ x, 0 < conductor x → 3 ∣ conductor x →
    ∃ χ, conductor (action.act x χ) < conductor x

def twistRelated (D : OneStepConductorLoweringData (X := X) (K := K))
    (x y : X) : Prop :=
  ∃ χ : QuasiCharacter K, D.action.act x χ = y

theorem twistRelated_equivalence
    (D : OneStepConductorLoweringData (X := X) (K := K)) :
    Equivalence (twistRelated D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨1, D.action.one_act x⟩
  · intro x y hxy
    obtain ⟨χ, hχ⟩ := hxy
    refine ⟨quasiCharacterInv χ, ?_⟩
    have h := D.action.act_then_inv x χ
    rw [hχ] at h
    exact h
  · intro x y z hxy hyz
    obtain ⟨χ₁, h₁⟩ := hxy
    obtain ⟨χ₂, h₂⟩ := hyz
    refine ⟨quasiCharacterMul χ₁ χ₂, ?_⟩
    rw [← h₂, ← h₁, D.action.mul_act]

theorem exists_prime_to_three_twist_of_one_step
    (D : OneStepConductorLoweringData (X := X) (K := K))
    {x : X} (hx : ¬ D.special x) :
    ∃ χ : QuasiCharacter K,
      PrimeToThreePositive (D.conductor (D.action.act x χ)) := by
  let R : X → X → Prop := twistRelated D
  have hR : Equivalence R := twistRelated_equivalence D
  have hspecial : ∀ {a b}, R a b → (D.special a ↔ D.special b) := by
    intro a b hab
    obtain ⟨χ, hχ⟩ := hab
    rw [← hχ]
    exact D.special_twist a χ
  have hzero : ∀ a, D.conductor a = 0 → D.special a :=
    D.zero_is_special
  have hlower : ∀ a, 0 < D.conductor a → 3 ∣ D.conductor a →
      ∃ b, R a b ∧ D.conductor b < D.conductor a := by
    intro a ha hdiv
    obtain ⟨χ, hχ⟩ := D.one_step_lowering a ha hdiv
    exact ⟨D.action.act a χ, ⟨χ, rfl⟩, hχ⟩
  obtain ⟨b, hab, hb⟩ := conductor_lowering_avoids_zero
    D.conductor R hR D.special hspecial hzero hlower hx
  obtain ⟨χ, hχ⟩ := hab
  refine ⟨χ, ?_⟩
  simpa [hχ] using hb

end

end GL3LLC
