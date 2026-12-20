import GL3LLC.CyclicWeilSign
import GL3LLC.LocalWeilEpsilon
import LanglandsFirstMainLemma.Delta.Elementary

/-!
# Unit scaling for epsilon factors induced from a cyclic cubic extension

A unit change of additive character preserves the conductor. In odd Galois
degree the determinant of the permutation representation is trivial, so
the induction constant is unchanged. The rank-one scaling law then gives
the scalar on the twist.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CyclicEpsilonScale

open LocalWeil CubicInductionConstant MonomialInduction ArtinTraceCharacter

variable (T M : Type) [Field T] [Field M]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [IsGalois T M]
  (hdeg : Module.finrank T M = 3) (hchar : residueCharacteristic T = 3)
  (ψ φ : LocalAddCharData T) (u : Tˣ) (hu : ord T (u : T) = 0)
  (hsc : ∀ x : T, φ.character x = ψ.character ((u : T)⁻¹ * x))

private theorem data_ext (h : ∀ x, φ.character x = ψ.character x) : φ = ψ := by
  have e := ContinuousAddChar.ext h
  cases φ with
  | mk f a hf =>
    cases ψ with
    | mk g b hg =>
      change f = g at e
      subst g
      cases hf.unique hg
      rfl

include hsc in
theorem scaled_data : φ = scaleAddCharData T ψ u⁻¹ := by
  apply data_ext
  intro x
  rw [scaleAddCharData_character_apply, Units.val_inv_eq_inv_val, hsc]

include hu hsc in
theorem line_scale (χ : LocalQuasiCharData T) (Γ : AdmissibleGamma T χ ψ)
    (Γ' : AdmissibleGamma T χ φ) (z : ℂ) :
    lineEpsilon T χ φ Γ' z = (χ.character u : ℂ)⁻¹ * lineEpsilon T χ ψ Γ z := by
  have h := scaled_data T ψ φ u hsc
  subst φ
  have ho : unitOrder T u⁻¹ = 0 := by
    apply WithTop.coe_injective (α := ℤ)
    rw [← ord_coe_eq_unitOrder, Units.val_inv_eq_inv_val, ord_inv, hu, neg_zero,
      WithTop.coe_zero]
  rw [lineEpsilon, lineEpsilon, delta_additive_scale T χ ψ u⁻¹ Γ Γ',
    scaleAddCharData_conductor, ho, add_zero, map_inv, Units.val_inv_eq_inv_val, mul_assoc]

include hdeg hchar hsc in
theorem lambda_scale : langlandsConstant T M φ = langlandsConstant T M ψ := by
  have h := scaled_data T ψ φ u hsc
  subst φ
  let δ := canonicalLocalQuasiCharData T (discriminantDet T M)
  have h2 : ringChar (ResidueField T) ≠ 2 := by
    change residueCharacteristic T ≠ 2
    rw [hchar]
    decide
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := T) (χ := δ) (ψ := ψ)
  let Γ' := scaleAdmissibleGamma T u⁻¹ Γ
  have hδ : δ.character u⁻¹ = 1 := by
    change discriminantDet T M u⁻¹ = 1
    rw [discriminantDet_eq_one_of_odd T M (by rw [hdeg]; decide)]
    rfl
  apply Units.ext
  rw [langlandsConstant_eq_deltaFinite_det T M hdeg h2 _ Γ',
    langlandsConstant_eq_deltaFinite_det T M hdeg h2 _ Γ,
    delta_additive_scale T δ ψ u⁻¹ Γ Γ', hδ, Units.val_one, one_mul]

include hdeg hchar hu hsc in
/-- Unit rescaling of the additive character for an induced line. -/
theorem induced_scale (χ : ContinuousQuasiChar M) (z : ℂ) :
    epsilon T (induced T M χ) φ z =
      (χ (Units.map (algebraMap T M).toMonoidHom u) : ℂ)⁻¹ *
        epsilon T (induced T M χ) ψ z := by
  let v := Units.map (algebraMap T M).toMonoidHom u
  have hv : ord M (v : M) = 0 := by
    change ord M (algebraMap T M (u : T)) = 0
    rw [ord_algebraMap, hu, smul_zero]
  have htrace (x : M) : (traceAddCharData T M φ).character x =
      (traceAddCharData T M ψ).character ((v : M)⁻¹ * x) := by
    rw [traceAddCharData_apply, traceAddCharData_apply, hsc]
    have he : (v : M)⁻¹ * x = (u : T)⁻¹ • x := by
      rw [Algebra.smul_def, map_inv₀]
      rfl
    rw [he, map_smul, smul_eq_mul]
  let ξ := canonicalLocalQuasiCharData M χ
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := M) (χ := ξ)
    (ψ := traceAddCharData T M ψ)
  obtain ⟨Γ'⟩ := AdmissibleGamma.exists_admissible (F := M) (χ := ξ)
    (ψ := traceAddCharData T M φ)
  change epsilon T (induced T M ξ.character) φ z =
    (ξ.character v : ℂ)⁻¹ * epsilon T (induced T M ξ.character) ψ z
  rw [epsilon_induced T M φ ξ Γ', epsilon_induced T M ψ ξ Γ,
    lambda_scale T M hdeg hchar ψ φ u hsc, line_scale M _ _ v hv htrace ξ Γ Γ',
    mul_left_comm]

include hdeg hchar hu hsc in
/-- Unit rescaling of the twisted cyclic cubic epsilon factor. -/
theorem twist_scale (χ : ContinuousQuasiChar M) (ν : ContinuousQuasiChar T) (z : ℂ) :
    epsilon T (twist (induced T M χ) (lift T ν)) φ z =
      (χ (Units.map (algebraMap T M).toMonoidHom u) * ν (u ^ 3) : ℂˣ).val⁻¹ *
        epsilon T (twist (induced T M χ) (lift T ν)) ψ z := by
  obtain ⟨i⟩ := twist_induced T M χ ν
  have he := epsilon_iso T _ _ (smooth_twist T _ _ (smooth_induced T M _))
    (smooth_induced T M _) i
  have hn : Units.map (Algebra.norm T)
      (Units.map (algebraMap T M).toMonoidHom u) = u ^ 3 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change Algebra.norm T (algebraMap T M (u : T)) = (u : T)^3
    rw [Algebra.norm_algebraMap, hdeg]
  rw [he φ z, he ψ z, induced_scale T M hdeg hchar ψ φ u hu hsc,
    ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.compNorm_apply, hn]

end GL3LLC.CyclicEpsilonScale
