import GL3LLC.DeligneHenniartLine
import GL3LLC.CyclicHighNorm

/-!
# High twist comparison for cubic induction

The two induction constants coincide. At depth 3d-4b the linearizer
of the base twist is accurate enough for the original inducing character
of Swan conductor 2b, even though it need not be a half-depth linearizer
over the cubic field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CyclicHighNorm

open LocalWeil ArtinTraceCharacter IwahoriDeterminantPhase MonomialInduction

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [IsTopologicalRing F] [IsModuleTopology F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3) (b : ℕ) (hb : 0 < b)
  (π : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (π : E))
  (hderiv : ord E (Polynomial.aeval (π : E)
    (Polynomial.derivative (minpoly F (π : E)))) = ((2 * (b : ℤ) + 2 : ℤ) : WithTop ℤ))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hhigh : 2*b < d)
  (t : Fˣ) (hlin : TwistCoefficient F ψ ν (t : F))
  (χ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (2*b+1))

theorem twist_epsilon (s : ℂ) :
    epsilon F (twist (induced F E χ) (lift F ν.character)) ψ s =
      epsilon F (induced F E (χ * ν.character.compNorm)) ψ s := by
  obtain ⟨i⟩ := twist_induced F E χ ν.character
  exact epsilon_iso F _ _ (smooth_twist F _ _ (smooth_induced F E _))
    (smooth_induced F E _) i ψ s

include hdeg hres hchar hb hπ hderiv hψ hd hhigh hlin hχ in
/-- Ratio of the two actual twisted induced factors, for every s. -/
theorem induced_ratio (s : ℂ) :
    epsilon F (twist (induced F E χ) (lift F ν.character)) ψ s =
      (χ (Units.map (algebraMap F E).toMonoidHom t) : ℂ)⁻¹ *
        epsilon F (twist (induced F E 1) (lift F ν.character)) ψ s := by
  have hcE : residueCharacteristic E = 3 := by
    letI : Algebra (ResidueField F) (ResidueField E) := (extensionResidueMap F E).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField E)).symm.trans hchar
  obtain ⟨hμ,he⟩ := high_norm F E hdeg hres hchar b hb π hπ hderiv ψ hψ ν d hd hhigh t hlin
  let μ : LocalQuasiCharData E := ⟨ν.character.compNorm, 3*d-2*b+1, hμ⟩
  let χ₀ : LocalQuasiCharData E := ⟨χ,2*b+1,hχ⟩
  let ξ : LocalQuasiCharData E := ⟨χ * ν.character.compNorm,3*d-2*b+1,
    hχ.mul_of_lt hμ (by omega)⟩
  let ψE := traceAddCharData F E ψ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E) (χ := μ) (ψ := ψE)
  obtain ⟨Γ'⟩ := AdmissibleGamma.exists_admissible (F := E) (χ := ξ) (ψ := ψE)
  let c := Units.map (algebraMap F E).toMonoidHom t
  have h := DeligneHenniart.high_line E ψE μ (3*d-2*b) rfl hcE χ₀ ξ rfl
    (by dsimp [χ₀]; omega) (3*d-4*b) (by omega) (by dsimp [χ₀]; omega) c he Γ Γ' s
  have hone : (1 : ContinuousQuasiChar E) * ν.character.compNorm = ν.character.compNorm := by
    ext u : 1
    rw [ContinuousQuasiChar.mul_apply]
    exact one_mul _
  rw [twist_epsilon F E ψ ν χ s, twist_epsilon F E ψ ν 1 s, hone]
  change epsilon F (induced F E ξ.character) ψ s =
    (χ₀.character c : ℂ)⁻¹ * epsilon F (induced F E μ.character) ψ s
  rw [epsilon_induced F E ψ ξ Γ', epsilon_induced F E ψ μ Γ, h, mul_left_comm]

end GL3LLC.CyclicHighNorm
