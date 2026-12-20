import GL3LLC.MonomialTwist

/-!
# Reducibility and the commutant of a finite image

For the inertia argument in lem:general-inertia, sum conjugates of a projection
onto a proper nonzero invariant subspace. The sum still has image in the
subspace, on which it acts by the order of the image group.
-/

namespace GL3LLC.CyclicRestriction

theorem exists_nonscalar {G : Type} [Group G] (V : FDRep ℂ G) (N : Subgroup G)
    (hfinite : Set.Finite (V.ρ '' (N : Set G))) (U : Submodule ℂ V)
    (hU : ∀ n ∈ N, ∀ v ∈ U, V.ρ n v ∈ U) (hne : U ≠ ⊥) (hproper : U ≠ ⊤) :
    ∃ B : Module.End ℂ V, (∀ n ∈ N, B * V.ρ n = V.ρ n * B) ∧
      ∀ c : ℂ, B ≠ c • (1 : Module.End ℂ V) := by
  classical
  let H := N.map V.ρ.toHomUnits
  have hfin : Set.Finite (H : Set (Module.End ℂ V)ˣ) := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn hfinite
    rintro x ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩
  letI : Fintype H := hfin.fintype
  let R : H →* Module.End ℂ V := (Units.coeHom _).comp H.subtype
  have hstable (x : H) (v : V) (hv : v ∈ U) : R x v ∈ U := by
    obtain ⟨n, hn, he⟩ := Subgroup.mem_map.mp x.property
    change (x.val.val) v ∈ U
    rw [← he]
    exact hU n hn v hv
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let P := U.projection W hW
  let B : Module.End ℂ V := ∑ x : H, R x * P * R x⁻¹
  refine ⟨B, ?_, ?_⟩
  · intro n hn
    let y : H := ⟨V.ρ.toHomUnits n, Subgroup.mem_map.mpr ⟨n, hn, rfl⟩⟩
    change B * R y = R y * B
    unfold B
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
    rw [show (Equiv.mulLeft y) x = y * x from rfl, map_mul,
      mul_assoc _ (R (y * x)⁻¹), ← map_mul R (y * x)⁻¹ y, mul_inv_rev,
      mul_assoc x⁻¹,
      inv_mul_cancel, mul_one]
    simp only [mul_assoc]
  · have himage (v : V) : B v ∈ U := by
      unfold B
      rw [LinearMap.sum_apply]
      exact U.sum_mem fun x _ => hstable x _ (Submodule.projection_apply_mem hW _)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hfix (x : H) : (R x * P * R x⁻¹) v = v := by
      simp only [Module.End.mul_apply, P,
        Submodule.projection_apply_of_mem_left hW (hstable x⁻¹ v hv)]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hnonzero : B v ≠ 0 := by
      unfold B
      rw [LinearMap.sum_apply]
      simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hv0
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hnonzero (by rw [hc, zero_smul]; rfl)
    apply hproper
    refine Submodule.eq_top_iff'.mpr fun w => (U.smul_mem_iff hc0).mp ?_
    rw [hc] at himage
    exact himage w

end GL3LLC.CyclicRestriction
