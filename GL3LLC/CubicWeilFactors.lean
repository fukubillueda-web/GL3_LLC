import GL3LLC.CubicWeilParameter
import GL3LLC.LocalWeilEpsilon

/-!
# The Weil epsilon exponent and Swan conductor in the cubic comparison

The trace character contributes w−1 to the exponent on E. In residue
degree one this is measured using the same residue cardinal as on F.
The conductor S−w+1 of the corrected line therefore gives exponent S
for the induced representation. Irreducibility eliminates the inertia
invariants in the passage from Artin to Swan.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open MonomialInduction CubicInductionConstant CubicNoNormPullback
open CubicStationaryArithmetic ArtinTraceCharacter EpsilonPower

noncomputable section

namespace LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The Artin conductor with the tame codimension removed. -/
def swan (V : FDRep ℂ (W F)) : ℕ :=
  artinConductor F V - (Module.finrank ℂ V - Module.finrank ℂ (inertiaFixed F V))

theorem swan_of_irreducible (V : FDRep ℂ (W F)) (h : Irreducible F V)
    (hdim : 1 < Module.finrank ℂ V) :
    swan F V = artinConductor F V - Module.finrank ℂ V := by
  rw [swan, inertiaFixed_eq_bot F V h hdim, finrank_bot, Nat.sub_zero]

theorem artin_of_power (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (a : ℂ) (r : ℕ) (h : ∀ s, epsilon F V ψ s = a * power F (r : ℤ) s) :
    artinConductor F V = r + Module.finrank ℂ V := by
  have he := exponent_recovery F (m := (artinConductor F V : ℤ) +
      (Module.finrank ℂ V : ℤ) * ψ.conductor) (central F V ψ).ne_zero h
  rw [hψ] at he
  omega

theorem lineEpsilon_cube (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ν : LocalQuasiCharData F) (hν : 0 < ν.conductor - 1) (Γ : AdmissibleGamma F ν ψ)
    (s : ℂ) :
    lineEpsilon F ν ψ Γ s ^ 3 =
      deltaFinite ν ψ Γ ^ 3 * power F ((3 * (ν.conductor - 1) : ℕ) : ℤ) s := by
  have he : ((3 * (ν.conductor - 1) : ℕ) : ℤ) = 3 * ((ν.conductor : ℤ) + ψ.conductor) :=
    by omega
  rw [lineEpsilon, mul_pow, he, power_triple]

end LocalWeil

namespace CubicWeil

open LocalWeil

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [IsTopologicalRing F] [IsModuleTopology F E]

theorem epsilon_twist (hres : residueDegree F E = 1) (w r : ℕ) (hwr : w ≤ r)
    (ψ : LocalAddCharData F) (hψE : (traceAddCharData F E ψ).conductor = (w : ℤ) - 1)
    (χ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) (θ : LocalQuasiCharData E)
    (hθ : θ.character = χ * (ν * discriminantDet F E).compNorm)
    (hc : θ.conductor = r - w + 1)
    (Γ : AdmissibleGamma E θ (traceAddCharData F E ψ)) (s : ℂ) :
    epsilon F (twist (sigma F E χ) (lift F ν)) ψ s =
      ((langlandsConstant F E ψ : ℂ) * deltaFinite θ (traceAddCharData F E ψ) Γ) *
        power F (r : ℤ) s := by
  have hi := sigma_twist_iso F E χ ν
  rw [← hθ] at hi
  obtain ⟨i⟩ := hi
  have he : (θ.conductor : ℤ) + (traceAddCharData F E ψ).conductor = (r : ℤ) := by omega
  rw [epsilon_iso F _ _ (smooth_twist F _ _ (smooth_sigma F E χ))
    (smooth_induced F E θ.character) i, epsilon_induced F E ψ θ Γ, lineEpsilon, he,
    power_eq_of_residueDegree_one F E hres, mul_assoc]

theorem conductors (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (m w : ℕ) (hm : w ≤ m)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hψE : (traceAddCharData F E ψ).conductor = (w : ℤ) - 1)
    (χ : ContinuousQuasiChar E)
    (h : TwistConductors F E m w (χ * (discriminantDet F E).compNorm))
    (ν : LocalQuasiCharData F) :
    let V := twist (sigma F E χ) (lift F ν.character)
    let r := S m (ν.conductor - 1)
    artinConductor F V = r + 3 ∧ swan F V = r := by
  let r := S m (ν.conductor - 1)
  have hr : w ≤ r := le_trans hm (le_max_left _ _)
  let θ : LocalQuasiCharData E :=
    { character := χ * (discriminantDet F E).compNorm * ν.character.compNorm
      conductor := r - w + 1
      isConductor := h ν }
  have hθ : θ.character = χ * (ν.character * discriminantDet F E).compNorm := by
    rw [mul_comm ν.character]
    exact mul_assoc _ _ _
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E)
    (χ := θ) (ψ := traceAddCharData F E ψ)
  have he := epsilon_twist F E hres w r hr ψ hψE χ ν.character θ hθ rfl Γ
  have ha := artin_of_power F _ ψ hψ _ r he
  have hi := irreducible_twist F _ (lift F ν.character) (irreducible_sigma F E hdeg m w χ h)
  have hd := (finrank_twist (sigma F E χ) (lift F ν.character)).trans
    (finrank_sigma F E hdeg χ)
  dsimp only
  rw [hd] at ha
  rw [swan_of_irreducible F _ hi (by rw [hd]; decide), ha, hd, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem conductors_sigma (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (m w : ℕ) (hm : w ≤ m)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hψE : (traceAddCharData F E ψ).conductor = (w : ℤ) - 1)
    (χ : ContinuousQuasiChar E)
    (h : TwistConductors F E m w (χ * (discriminantDet F E).compNorm)) :
    artinConductor F (sigma F E χ) = m + 3 ∧ swan F (sigma F E χ) = m := by
  have h₀ := conductors F E hdeg hres m w hm ψ hψ hψE χ h (trivialQuasiCharData F)
  change artinConductor F (twist (sigma F E χ) (lift F 1)) = S m 0 + 3 ∧
    swan F (twist (sigma F E χ) (lift F 1)) = S m 0 at h₀
  simpa [S] using h₀

end CubicWeil
end
end GL3LLC
