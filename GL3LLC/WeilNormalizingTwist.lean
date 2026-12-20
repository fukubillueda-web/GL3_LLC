import GL3LLC.HighTwistRestriction
import GL3LLC.UnramifiedSelfTwists

/-!
# Determinant normalization by an unramified character

Applying the unramified central-value identity twice, with a second
character of infinite order on Frobenius, recovers invariance of the
Artin conductor. A cube root then normalizes the determinant without
changing the Swan conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicInductionConstant LocalCorrectionCharacter

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open Filter Topology in
/-- An unramified character has an arbitrary prescribed value on the uniformizer. -/
theorem exists_unramified_value (π : Fˣ) (hπ : ord F (π : F) = 1) (z : ℂˣ) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧ ν π = z := by
  let f : Fˣ →* ℂˣ :=
    { toFun := fun u => z ^ unitGroupOrderOfUnit F u
      map_one' := by
        have h : unitGroupOrderOfUnit F 1 = 0 := by
          apply WithTop.coe_eq_coe.mp
          simpa using (unitGroupOrderOfUnit_spec F 1).symm
        rw [h, zpow_zero]
      map_mul' := fun u v => by rw [unitGroupOrderOfUnit_mul, zpow_add] }
  have hf (u : Fˣ) (hu : u ∈ unitGroup F) : f u = 1 := by
    have h : unitGroupOrderOfUnit F u = 0 := by
      rw [mem_unitGroup_iff_ord_eq_zero, unitGroupOrderOfUnit_spec, WithTop.coe_eq_zero] at hu
      exact hu
    change z ^ unitGroupOrderOfUnit F u = 1
    rw [h, zpow_zero]
  have hc : Continuous f := by
    apply continuous_of_continuousAt_one f
    change Tendsto f (𝓝 (1 : Fˣ)) (𝓝 (f 1))
    rw [map_one, tendsto_def]
    intro s hs
    apply (unitFiltration_hasBasis_nhds_one F).mem_iff.mpr
    refine ⟨0, trivial, fun u hu => ?_⟩
    change f u ∈ s
    rw [hf u (unitFiltration_le_unitGroup F 1 hu)]
    exact mem_of_mem_nhds hs
  refine ⟨⟨f, hc⟩, hf, ?_⟩
  change z ^ unitGroupOrderOfUnit F π = z
  have h : unitGroupOrderOfUnit F π = 1 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec, hπ, WithTop.coe_one]
  rw [h, zpow_one]

/-- An unramified twist preserves the Artin conductor in every rank. -/
theorem artin_unramified_twist (R : FDRep ℂ (W F)) (hs : smooth F R)
    (ψ : LocalAddCharData F) (μ : W F →* ℂˣ) (hu : unramified F μ) :
    artinConductor F (twist R μ) = artinConductor F R := by
  let z := Units.mk0 ((2 : ℝ) : ℂ) (by norm_num)
  obtain ⟨η, hη, he⟩ := exists_unramified F z
  obtain ⟨t, ht⟩ := (frobenius_degree F).1
  have hμη : unramified F (μ * η) := fun g hg => by
    rw [MonoidHom.mul_apply, hu g hg, hη g hg, one_mul]
  have h := central_unramified F _ (smooth_unramified_twist F R hs μ hu) ψ η hη t ht
  rw [twist_twist, central_unramified F R hs ψ _ hμη t ht,
    central_unramified F R hs ψ _ hu t ht, finrank_twist, MonoidHom.mul_apply, he t ht,
    mul_zpow, ← mul_assoc] at h
  have hi : Function.Injective (fun n : ℤ => z ^ n) := by
    intro m n hmn
    apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zpow, Complex.ofReal_zpow]
    simpa only [Units.val_zpow_eq_zpow_val, z, Units.val_mk0] using congrArg Units.val hmn
  have ha := hi (mul_left_cancel h)
  omega

/-- A common unramified twist can normalize the determinant while preserving Swan. -/
theorem normalizing_twist (R : FDRep ℂ (W F)) (hs : smooth F R) (hi : Irreducible F R)
    (hd : Module.finrank ℂ R = 3) (ψ : LocalAddCharData F) (_hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      swan F (twist R (lift F ν)) = swan F R ∧
      ∀ g : W F, recMap F g = π → determinantCharacter (twist R (lift F ν)) g = 1 := by
  obtain ⟨ω, hω⟩ := determinant_lift F R hs
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ω π : ℂ)⁻¹ (by decide : 0 < 3)
  have hn : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hz
    exact inv_ne_zero (ω π).ne_zero hz.symm
  obtain ⟨ν, hu, hv⟩ := exists_unramified_value F π hπ (Units.mk0 z hn)
  refine ⟨ν, hu, ?_, fun g hg => ?_⟩
  · have hν : unramified F (lift F ν) :=
      fun g hg => hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg)
    have hdim : 1 < Module.finrank ℂ R := by omega
    rw [swan_of_irreducible F _ (CubicWeil.irreducible_twist F R _ hi) hdim,
      swan_of_irreducible F R hi hdim, finrank_twist, artin_unramified_twist F R hs ψ _ hν]
  · have hc : ν π ^ 3 = (ω π)⁻¹ := by
      apply Units.ext
      rw [hv, Units.val_pow_eq_pow_val, Units.val_mk0, hz, Units.val_inv_eq_inv_val]
    rw [determinantCharacter_twist, MonoidHom.mul_apply, MonoidHom.pow_apply,
      hω, lift_apply, lift_apply, hg, hd, hc, mul_inv_cancel]

end GL3LLC.LocalWeil
