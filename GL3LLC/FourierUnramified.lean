import GL3LLC.FourierWeilLine
import GL3LLC.FourierFiniteLine

/-!
# Unramified twists and geometric Frobenius

At additive conductor minus one, the rank-one central factor evaluates an
unramified character on an inverse uniformizer. Comparing with the arithmetic
Frobenius twist formula fixes the sign in the geometric convention.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil FiniteGaloisRepresentations MonomialInduction

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem twist_trivial_line (μ : W F →* ℂˣ) :
    twist (lineRep (1 : W F →* ℂˣ)) μ = lineRep μ := by
  apply congrArg (FDRep.of (V := ℂ) (R := ℂ) (G := W F))
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro z
  let v : ℂ := z
  change (μ g : ℂ) * (1 * v) = (μ g : ℂ) * v
  rw [one_mul]

private theorem unramified_line_value (χ : LocalQuasiCharData F) (hχ : χ.conductor = 0)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (g : W F)
    (hg : ord F (recMap F g : F) = 1) :
    central F (lineRep (lift F χ.character)) ψ = (lift F χ.character g)⁻¹ := by
  let γ : AdmissibleGamma F χ ψ :=
    ⟨(recMap F g)⁻¹, by rw [Units.val_inv_eq_inv_val, ord_inv, hg, hχ, hψ]; norm_num⟩
  apply Units.ext
  rw [line_central F χ ψ γ, deltaFinite_conductor_zero F χ hχ]
  change (χ.character (recMap F g)⁻¹ : ℂ) = ((χ.character (recMap F g))⁻¹ : ℂˣ)
  rw [map_inv]

/-- An arithmetic Frobenius lift and a Weil element mapping to a uniformizer
have inverse values under every unramified character. -/
theorem unramified_frobenius (μ : W F →* ℂˣ) (hu : unramified F μ)
    (g : W F) (hg : ord F (recMap F g : F) = 1) (t : W F) (ht : t ∈ frobeniusLifts F) :
    μ t = (μ g)⁻¹ := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨ν, rfl, hν⟩ := unramified_quasiChar F μ hu
  let χ : LocalQuasiCharData F :=
    ⟨ν, 0, IsMultiplicativeConductor.of_zero (fun u hu => hν u (unitFiltration_zero F ▸ hu))⟩
  let ι := trivialQuasiCharData F
  have H := central_unramified F _ (smooth_line F ι) ψ (lift F ν) hu t ht
  rw [line_artin F ι, lineRep_finrank, unramified_line_value F ι rfl ψ hψ g hg,
    hψ, show ι.conductor = 0 by rfl] at H
  have hι : lift F ι.character = 1 := rfl
  rw [hι, twist_trivial_line, show lift F ν = lift F χ.character by rfl,
    unramified_line_value F χ rfl ψ hψ g hg] at H
  norm_num at H
  exact H.symm

/-- An unramified twist leaves the fixed submodule unchanged. -/
theorem inertia_fixed_twist (V : FDRep ℂ (W F)) (μ : W F →* ℂˣ) (hu : unramified F μ) :
    inertiaFixed F (twist V μ) = (inertiaFixed F V : Submodule ℂ V) := by
  apply Submodule.ext
  intro x
  let v : V := x
  change (∀ g : W F, small F ∅ g → (μ g : ℂ) • V.ρ g v = v) ↔
    ∀ g : W F, small F ∅ g → V.ρ g v = v
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  rw [hu g hg, Units.val_one, one_smul]

/-- On inertia invariants the twist multiplies every eigenvalue by the
unramified scalar, including for the negative Frobenius action. -/
theorem inertia_det_twist (V : FDRep ℂ (W F)) (μ : W F →* ℂˣ)
    (hu : unramified F μ) (g : W F) :
    LinearMap.det (-inertiaFixedAction F (twist V μ) g) =
      (μ g : ℂ) ^ Module.finrank ℂ (inertiaFixed F V) *
        LinearMap.det (-inertiaFixedAction F V g) := by
  let e := LinearEquiv.ofEq _ _ (inertia_fixed_twist F V μ hu)
  rw [← LinearMap.det_conj _ e, ← LinearMap.det_smul]
  congr 1
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (smul_neg (μ g : ℂ) (V.ρ g v.val)).symm

end GL3LLC.Fourier
