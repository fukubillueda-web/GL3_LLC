import GL3LLC.Section17NormalizedCountAdapter
import GL3LLC.Section17WeilLoweringCompletion2
import GL3LLC.ConcreteGL3Section17Instantiation

namespace GL3LLC

universe u v

/--
Lower-level conductor-lowering input for Section 17.

The target bounds are the representation-theoretic single-break statements
before cancellation of the positive tame scale.  The strict conductor decrease
and the iteration to prime-to-three conductor are derived in Lean below.
-/
structure ConcreteSection17LoweringWitness
    (F : Type u) (W : Type v) [Monoid F]
    (twisting : GL3TwistingData F W)
    (family : UnramifiedCubicFamily F W) where
  automorphic_special_twist :
    ∀ (π : SupercuspidalGL3 F) (χ : QuasiCharacter F),
      family.automorphicMember π ↔
        family.automorphicMember (twisting.automorphic.act π χ)
  automorphic_zero_is_special :
    ∀ π : SupercuspidalGL3 F,
      π.swanConductor = 0 → family.automorphicMember π
  automorphic_target_bound :
    ∀ π : SupercuspidalGL3 F,
      0 < π.swanConductor → 3 ∣ π.swanConductor →
        ∃ (χ : QuasiCharacter F) (e s : Nat),
          0 < e ∧
          e * (twisting.automorphic.act π χ).swanConductor = s ∧
          s < e * π.swanConductor

  weil_special_twist :
    ∀ (σ : IrreducibleWeil3 F W) (χ : QuasiCharacter F),
      family.weilMember σ ↔
        family.weilMember (twisting.weil.act σ χ)
  weil_zero_is_special :
    ∀ σ : IrreducibleWeil3 F W,
      σ.swanConductor = 0 → family.weilMember σ
  weil_target_bound :
    ∀ σ : IrreducibleWeil3 F W,
      0 < σ.swanConductor → 3 ∣ σ.swanConductor →
        ∃ (χ : QuasiCharacter F) (e s : Nat),
          0 < e ∧
          e * (twisting.weil.act σ χ).swanConductor = s ∧
          s < e * σ.swanConductor

namespace ConcreteSection17LoweringWitness

variable {F : Type u} {W : Type v} [Monoid F]
variable {twisting : GL3TwistingData F W}
variable {family : UnramifiedCubicFamily F W}

theorem automorphic_one_step
    (D : ConcreteSection17LoweringWitness F W twisting family)
    (π : SupercuspidalGL3 F)
    (hpos : 0 < π.swanConductor) (hdiv : 3 ∣ π.swanConductor) :
    ∃ χ : QuasiCharacter F,
      (twisting.automorphic.act π χ).swanConductor < π.swanConductor := by
  obtain ⟨χ, e, s, he, hscale, hbound⟩ :=
    D.automorphic_target_bound π hpos hdiv
  exact ⟨χ, strict_swan_decrease_of_scaled_target he hscale hbound⟩

theorem weil_one_step
    (D : ConcreteSection17LoweringWitness F W twisting family)
    (σ : IrreducibleWeil3 F W)
    (hpos : 0 < σ.swanConductor) (hdiv : 3 ∣ σ.swanConductor) :
    ∃ χ : QuasiCharacter F,
      (twisting.weil.act σ χ).swanConductor < σ.swanConductor := by
  obtain ⟨χ, e, s, he, hscale, hbound⟩ :=
    D.weil_target_bound σ hpos hdiv
  exact ⟨χ, strict_swan_decrease_of_scaled_target he hscale hbound⟩

def toAutomorphicOneStepData
    (D : ConcreteSection17LoweringWitness F W twisting family) :
    ConcreteSection17OneStepAutomorphicData F W twisting family :=
  { special_twist := D.automorphic_special_twist
    zero_is_special := D.automorphic_zero_is_special
    one_step_lowering := D.automorphic_one_step }

theorem weil_lowering
    (D : ConcreteSection17LoweringWitness F W twisting family)
    (σ : IrreducibleWeil3 F W) (hnot : ¬ family.weilMember σ) :
    ∃ χ : QuasiCharacter F,
      PrimeToThreePositive (twisting.weil.act σ χ).swanConductor := by
  exact section17_exists_prime_to_three_twist
    twisting.weil
    (fun τ : IrreducibleWeil3 F W => τ.swanConductor)
    family.weilMember
    D.weil_special_twist
    D.weil_zero_is_special
    D.weil_one_step
    hnot

end ConcreteSection17LoweringWitness

/--
Reduced Section 17 certificate.

Compared with `ConcreteSection17Certificate`, this does not assume the
normalized cardinality equality, the automorphic one-step lowering theorem, or
the final Weil lowering theorem.  Those conclusions are derived by the
adapters above from orbit-normalization data and scaled single-break bounds.
-/
structure ConcreteSection17ReducedCertificate
    (F : Type u) (W : Type v) [Monoid F] where
  twisting : GL3TwistingData F W
  epsilonCompatibility : ConcreteSection17EpsilonTransport twisting
  family : UnramifiedCubicFamily F W
  counts : ConcreteSection17NormalizedCountWitness F W
  lowering : ConcreteSection17LoweringWitness F W twisting family
  localConverse :
    ∀ (σ : IrreducibleWeil3 F W)
      (π₁ π₂ : SupercuspidalGL3 F),
      GL3Matching π₁ σ → GL3Matching π₂ σ → π₁ = π₂

namespace ConcreteSection17ReducedCertificate

variable {F : Type u} {W : Type v} [Monoid F]

noncomputable def toCertificate
    (D : ConcreteSection17ReducedCertificate F W) :
    ConcreteSection17Certificate F W := by
  classical
  exact
    { twisting := D.twisting
      epsilonCompatibility := D.epsilonCompatibility
      family := D.family
      counts := D.counts.toNormalizedCountData
      oneStep := D.lowering.toAutomorphicOneStepData
      weilLowering := D.lowering.weil_lowering
      localConverse := D.localConverse }


/-- The manuscript-facing Section 17 conclusion from the reduced certificate. -/
theorem concrete_GL3_bijection_of_reduced_certificate
    (D : ConcreteSection17ReducedCertificate F W) :
    ∃ e : SupercuspidalGL3 F ≃ IrreducibleWeil3 F W,
      ∀ π, GL3Matching π (e π) := by
  exact concrete_GL3_bijection_of_certificate D.toCertificate

end ConcreteSection17ReducedCertificate

end GL3LLC
