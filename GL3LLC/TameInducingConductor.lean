import GL3LLC.FourierTameInduction
import GL3LLC.UnramifiedCubicFactors

/-!
# Recovering the conductor of a tame inducing line

Comparing exponents in the induction law measures the upstairs Swan
conductor in units of the residue degree. Coprimality with the degree
therefore forces total ramification.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open EpsilonPower ArtinTraceCharacter

variable (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The induction law expressed using the base residue cardinality. -/
theorem artin_induced (ψ : LocalAddCharData F) (χ : LocalQuasiCharData E) :
    (artinConductor F (induced F E χ.character) : ℤ) +
      (Module.finrank F E : ℤ) * ψ.conductor =
        (residueDegree F E : ℤ) * ((χ.conductor : ℤ) + (traceAddCharData F E ψ).conductor) := by
  obtain ⟨c, hc⟩ := line_induction F E ψ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E)
    (χ := χ) (ψ := traceAddCharData F E ψ)
  refine exponent_recovery F (b := (c : ℂ) * deltaFinite χ (traceAddCharData F E ψ) Γ)
    (central F (induced F E χ.character) ψ).ne_zero ?_
  intro s
  have h := hc χ Γ s
  rw [epsilon, induced_finrank, lineEpsilon, power_residueDegree F E, ← mul_assoc] at h
  exact h

variable (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (χ : ContinuousQuasiChar E) (hi : Irreducible F (induced F E χ))

include ht hi in
/-- For an irreducible tame induction, the Swan conductor scales by
the residue degree. The formula includes unramified lines. -/
theorem swan_tame_induced :
    swan F (induced F E χ) =
      residueDegree F E * ((canonicalLocalQuasiCharData E χ).conductor - 1) := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have ha := artin_induced F E ψ (canonicalLocalQuasiCharData E χ)
  rw [hψ, Fourier.tame_trace_conductor F E ht ψ hψ, mul_neg_one] at ha
  change (artinConductor F (induced F E χ) : ℤ) + _ = _ at ha
  by_cases hc : 0 < (canonicalLocalQuasiCharData E χ).conductor
  · have hpos : ((canonicalLocalQuasiCharData E χ).conductor : ℤ) + -1 =
        ↑((canonicalLocalQuasiCharData E χ).conductor - 1) := by omega
    rw [hpos, ← Nat.cast_mul] at ha
    rw [swan, Fourier.induced_no_fixed F E χ hc hi, finrank_bot, Nat.sub_zero,
      induced_finrank]
    omega
  have hzero : (canonicalLocalQuasiCharData E χ).conductor = 0 := by omega
  rw [hzero, Nat.cast_zero, zero_add, mul_neg_one] at ha
  rw [hzero, Nat.zero_sub, mul_zero]
  have hres := residueDegree_pos F E
  by_cases hd : 1 < Module.finrank F E
  · rw [swan_of_irreducible F _ hi (by rwa [induced_finrank]), induced_finrank]
    omega
  rw [swan, show artinConductor F (induced F E χ) = 0 by omega, Nat.zero_sub]

include ht hi in
/-- Coprime degree and positive Swan conductor force total ramification
and recover the exact multiplicative conductor of the inducing line. -/
theorem tame_inducing_conductor (m : ℕ) (hm : 0 < m)
    (hsw : swan F (induced F E χ) = m) (hcop : (Module.finrank F E).Coprime m) :
    residueDegree F E = 1 ∧ IsMultiplicativeConductor E χ (m + 1) := by
  rw [swan_tame_induced F E ht χ hi] at hsw
  have hr : residueDegree F E = 1 := by
    apply Nat.eq_one_of_dvd_coprimes hcop
    · rw [finrank_eq_ramificationIndex_mul_residueDegree]
      exact Nat.dvd_mul_left _ _
    exact ⟨_, hsw.symm⟩
  rw [hr, one_mul] at hsw
  refine ⟨hr, ?_⟩
  rw [show m + 1 = (canonicalLocalQuasiCharData E χ).conductor by omega]
  exact (canonicalLocalQuasiCharData E χ).isConductor

end GL3LLC.LocalWeil
