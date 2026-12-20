import GL3LLC.ClassicalRefinement
import GL3LLC.ClassicalLocalConverse

/-!
# The inverse refined Swan class of a matched twist

A tame multiplier leaves the quadratic linearizer and its two depths
unchanged. Thus the shifted point, trace and Gaussian remain the same,
and only the tame value on the norm of the point survives in the ratio.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The same coefficient works even if the product drops from tame to unramified. -/
theorem linearizes_mul_tame (ψ : LocalAddCharData F)
    (ν : LocalQuasiCharData F) (c : F) (hc : Linearizes F ψ ν c)
    (η : ContinuousQuasiChar F) (hη : ∀ u ∈ unitFiltration F 1, η u = 1)
    (μ : LocalQuasiCharData F) (hμ : μ.character = ν.character * η) :
    μ.conductor - 1 = ν.conductor - 1 ∧ Linearizes F ψ μ c := by
  have hval (j : ℕ) (u : Fˣ) (hu : u ∈ unitFiltration F (j+1)) :
      μ.character u = ν.character u := by
    rw [hμ, ContinuousQuasiChar.mul_apply, hη u (unitFiltration_antitone F (by omega) hu),
      mul_one]
  have he (j : ℕ) : μ.conductor ≤ j+1 ↔ ν.conductor ≤ j+1 := by
    rw [← μ.trivialOnUnitFiltration_iff, ← ν.trivialOnUnitFiltration_iff]
    exact ⟨fun h u hu => (hval j u hu).symm.trans (h u hu),
      fun h u hu => (hval j u hu).trans (h u hu)⟩
  have hd : μ.conductor - 1 = ν.conductor - 1 := by
    have h₁ := (he (μ.conductor-1)).mp (by omega)
    have h₂ := (he (ν.conductor-1)).mpr (by omega)
    omega
  refine ⟨hd, ?_⟩
  unfold Linearizes
  rw [hd]
  exact ⟨hc.1, fun u hu => (hval _ u hu).trans (hc.2.1 u hu),
    fun u hu => (hval _ u hu).trans (hc.2.2 u hu)⟩

end GL3LLC.CubicWeil

namespace GL3LLC.CubicParameter

open CubicStationaryArithmetic CubicComparison LocalWeil GodementJacquet

variable {F M : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup M] [Module ℂ M] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (ρ : Representation ℂ (Group3 F) M) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (τ : FDRep ℂ (W F)) (hM : Matches F A.E ψ m ξ ρ τ)
  (ν : LocalQuasiCharData F) (c : F) (hc : CubicWeil.Linearizes F ψ ν c)
  (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E c)
  (ho : ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ))

include hψ hp hmodel hc hx ho

/-- The full automorphic factor transforms by the tame value on the inverse norm. -/
theorem tame_twist_factor (η : ContinuousQuasiChar F) (hη : ∀ u ∈ unitFiltration F 1, η u = 1)
    (s : ℂ) :
    GodementJacquet.epsilon F (twist F ρ (ν.character * η)) ψ s =
      (η (normUnits F A.E x) : ℂ)⁻¹ * GodementJacquet.epsilon F (twist F ρ ν.character) ψ s := by
  let μ := canonicalLocalQuasiCharData F (ν.character * η)
  obtain ⟨hd, hc'⟩ := CubicWeil.linearizes_mul_tame F ψ ν c hc η hη μ rfl
  have ho' : ord A.E (x:A.E) = ((-(S m (μ.conductor-1):ℤ)):WithTop ℤ) := by rw [hd, ho]
  have hv := (A.conceptual_factor_at ψ hψ hp ρ ξ hmodel μ c hc' x hx ho').2 s
  have hμ : μ.character = ν.character * η := rfl
  simp only [hd, hμ] at hv
  rw [hv, (A.conceptual_factor_at ψ hψ hp ρ ξ hmodel ν c hc x hx ho).2 s,
    ContinuousQuasiChar.mul_apply, Units.val_mul, mul_inv]
  ring

include hM in
/-- The norm of the shifted element represents the inverse refined Swan class. -/
theorem match_class :
    InverseClass F (MonomialInduction.twist τ (lift F ν.character)) ψ (normUnits F A.E x) := by
  intro η hη s
  rw [MonomialInduction.twist_twist, ← lift_mul, epsilon_all F ψ m ξ ρ τ hM,
    epsilon_all F ψ m ξ ρ τ hM]
  exact A.tame_twist_factor ψ hψ hp ρ ξ hmodel ν c hc x hx ho η hη s

end GL3LLC.CubicParameter
