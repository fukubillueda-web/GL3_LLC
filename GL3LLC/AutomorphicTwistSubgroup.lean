import GL3LLC.AutomorphicRootBound
import GL3LLC.ClassicalGodementJacquet
import GL3LLC.Section17ActualSelfTwists
import GL3LLC.IwahoriDeterminantPhase

/-!
# The self-twist subgroup of an automorphic representation

Tensoring an intertwiner by the inverse character and reversing it shows
that the positive determinant convention gives the same self-twists as
the inverse convention. Bundling a character with its exact conductor then
transfers the leading digit criterion and the degree-nine bound.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicSelfTwist

open GodementJacquet Section17ActualSelfTwists Section17IwahoriFixedVector
open CubicTwistResidue IwahoriDeterminantPhase

variable (F : Type) [Field F] [TopologicalSpace F] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V)

/-- Equivalence of the two determinant twist conventions for self-twists. -/
theorem inverse_equiv (η : ContinuousQuasiChar F) :
    Nonempty (Representation.Equiv ρ (twist F ρ η)) ↔ IsSelfTwist ρ η := by
  unfold IsSelfTwist twist
  constructor
  · rintro ⟨e⟩
    exact ⟨by simpa only [inverseDeterminantTwist_cancel_left] using
      (inverseDeterminantTwistEquiv η e).symm⟩
  · rintro ⟨e⟩
    exact ⟨by simpa only [inverseDeterminantTwist_cancel] using
      (inverseDeterminantTwistEquiv η⁻¹ e).symm⟩

/-- The subgroup of continuous characters that preserve the representation
up to an equivariant complex-linear equivalence. -/
def X : Subgroup (ContinuousQuasiChar F) where
  carrier := {η | Nonempty (Representation.Equiv ρ (twist F ρ η))}
  one_mem' := by
    change Nonempty (Representation.Equiv ρ (twist F ρ 1))
    rw [twist, show (1 : ContinuousQuasiChar F)⁻¹ = 1 by ext; simp,
      inverseDeterminantTwist_one]
    exact ⟨Representation.Equiv.refl ρ⟩
  mul_mem' := by
    rintro η μ ⟨e⟩ ⟨f⟩
    refine ⟨?_⟩
    rw [twist, mul_inv η μ]
    simpa only [twist, inverseDeterminantTwist_mul] using
      f.trans (inverseDeterminantTwistEquiv μ⁻¹ e)
  inv_mem' := by
    intro η h
    change Nonempty (Representation.Equiv ρ (twist F ρ η⁻¹))
    rw [twist, inv_inv η]
    exact (inverse_equiv F ρ η).mp h

theorem mem_X (η : ContinuousQuasiChar F) :
    η ∈ X F ρ ↔ Nonempty (Representation.Equiv ρ (twist F ρ η)) := Iff.rfl

theorem coe_X : (X F ρ : Set (ContinuousQuasiChar F)) = selfTwistingCharacters ρ :=
  Set.ext (inverse_equiv F ρ)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  (b : ℕ) (hb : 0 < b) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (S B : ResidueField F)
  (hX : ∀ ν : LocalQuasiCharData F, ν.character ≠ 1 →
    Nonempty (Representation.Equiv ρ (twist F ρ ν.character)) →
    IsMultiplicativeConductor F ν.character (b+1) ∧
    ∃ c : F, ∃ hc : ord F c = ((-(b : ℤ)) : WithTop ℤ),
      TwistCoefficient F ψ ν c ∧
      let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
      γ ^ 9 + S ^ 3 * γ ^ 3 + B ^ 2 * γ = 0)

private theorem linearization (ν : LocalQuasiCharData F)
    (hcond : IsMultiplicativeConductor F ν.character (b+1))
    (c : F) (hc : TwistCoefficient F ψ ν c) :
    ∀ u ∈ unitFiltration F (b/2 + 1), ν.character u = ψ.character (c * ((u : F) - 1)) := by
  simpa only [ν.isConductor.unique hcond, Nat.add_sub_cancel] using hc.2

include hX in
theorem conductor (η : ContinuousQuasiChar F) (hη : η ∈ X F ρ) (hn : η ≠ 1) :
    IsMultiplicativeConductor F η (b+1) :=
  (hX (canonicalLocalQuasiCharData F η) hn hη).1

include hX hb hψ hϖ

/-- Leading residues distinguish all self-twists, including the identity
with coefficient zero. -/
theorem eq_iff_digit_eq (η η' : X F ρ) (c c' : F)
    (r r' : ringOfIntegers F) (hr : (r : F) = c * (ϖ : F)^b)
    (hr' : (r' : F) = c' * (ϖ : F)^b)
    (hl : ∀ u ∈ unitFiltration F (b/2+1), η.val u = ψ.character (c * ((u : F)-1)))
    (hl' : ∀ u ∈ unitFiltration F (b/2+1), η'.val u = ψ.character (c' * ((u : F)-1))) :
    η = η' ↔ residueMap F r = residueMap F r' :=
  AutomorphicRootBound.eq_iff_digit_eq F b hb ψ hψ ϖ hϖ (X F ρ)
    (conductor F ρ b ψ ϖ hϖ S B hX) η η' c c' r r' hr hr' hl hl'

/-- Nontrivial self-twists are equal precisely when the leading residues
of any two of their twist coefficients agree. -/
theorem eq_iff_leading_eq (ν ν' : LocalQuasiCharData F)
    (hn : ν.character ≠ 1) (hn' : ν'.character ≠ 1)
    (hν : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))
    (hν' : Nonempty (Representation.Equiv ρ (twist F ρ ν'.character)))
    (c c' : F) (hc : ord F c = ((-(b : ℤ)) : WithTop ℤ))
    (hc' : ord F c' = ((-(b : ℤ)) : WithTop ℤ))
    (hl : TwistCoefficient F ψ ν c) (hl' : TwistCoefficient F ψ ν' c') :
    ν.character = ν'.character ↔
      residueMap F (leadingUnit F ϖ hϖ b c hc) = residueMap F (leadingUnit F ϖ hϖ b c' hc') := by
  have he := eq_iff_digit_eq F ρ b hb ψ hψ ϖ hϖ S B hX
    ⟨ν.character, hν⟩ ⟨ν'.character, hν'⟩ c c'
    (leadingUnit F ϖ hϖ b c hc) (leadingUnit F ϖ hϖ b c' hc') rfl rfl
    (linearization F b ψ ν (hX ν hn hν).1 c hl)
    (linearization F b ψ ν' (hX ν' hn' hν').1 c' hl')
  exact Subtype.ext_iff.symm.trans he

/-- The leading root condition gives the bound for the actual representation. -/
theorem card_le_nine : Finite (X F ρ) ∧ Nat.card (X F ρ) ≤ 9 := by
  apply AutomorphicRootBound.card_le_nine F b hb ψ hψ ϖ hϖ (X F ρ) S B
  intro η hη hn
  let ν := canonicalLocalQuasiCharData F η
  obtain ⟨hcond, c, hc, hl, hr⟩ := hX ν hn hη
  exact ⟨hcond, c, hc, linearization F b ψ ν hcond c hl, hr⟩

/-- The same bound in the inverse determinant convention of Section 17. -/
theorem selfTwistingCharacters_bound :
    (selfTwistingCharacters ρ).Finite ∧ (selfTwistingCharacters ρ).ncard ≤ 9 := by
  rw [← coe_X F ρ, ← Nat.card_coe_set_eq, ← Set.finite_coe_iff]
  exact card_le_nine F ρ b hb ψ hψ ϖ hϖ S B hX

end GL3LLC.AutomorphicSelfTwist
