import GL3LLC.LocalUnramDVR
import Mathlib.NumberTheory.MulChar.Basic

/-!
# Extending the inverse base character to the split coefficient ring

The restriction of the base twist to units factors through the image of
those units in O_L / p_L^M. Divisibility of the complex units extends it
to the full group of units there. Extend by zero on nonunits.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.DVR

noncomputable section

private theorem extend {A B : Type} [CommGroup A] [CommGroup B]
    (f : A →* B) (t : A →* ℂˣ) (hk : f.ker ≤ t.ker) :
    ∃ e : B →* ℂˣ, ∀ a, e (f a) = t a := by
  have hp : f.rangeRestrict.ker ≤ t.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let p := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨t,hp⟩
  letI := CubicResidueData.complexUnitsDivisible
  obtain ⟨w,hw⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.range.subtype) (fun _ _ h => Subtype.ext h)
    (MonoidHom.toAdditive p)
  refine ⟨MonoidHom.toAdditive.symm w, ?_⟩
  intro a
  have h := congrArg Additive.toMul
    (DFunLike.congr_fun hw (Additive.ofMul (f.rangeRestrict a)))
  exact h.trans (f.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) ⟨t,hp⟩ a)

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L]
  (M : ℕ)

def unitMap : unitFiltration F 0 →* (R L M)ˣ :=
  (Units.map ((red L M).comp
    (algebraMap (ringOfIntegers F) (ringOfIntegers L))).toMonoidHom).comp
    (unitGroupMulEquivRingOfIntegers F).toMonoidHom

theorem unitMap_apply (u : unitFiltration F 0) :
    (unitMap F L M u : R L M) =
      red L M (algebraMap (ringOfIntegers F) (ringOfIntegers L)
        (unitGroupMulEquivRingOfIntegers F u : ringOfIntegers F)) := rfl

set_option maxHeartbeats 400000 in
theorem extension (he : ramificationIndex F L = 1) (hm : 0 < M)
    (ν : ContinuousQuasiChar F) (hν : (canonicalLocalQuasiCharData F ν).conductor = M) :
    ∃ η : R L M →* ℂ, ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ν u.val:ℂ)⁻¹ := by
  let t := (ν.toMonoidHom.comp (unitFiltration F 0).subtype)⁻¹
  have hk : (unitMap F L M).ker ≤ t.ker := by
    intro u hu
    have h : (unitMap F L M u:R L M) = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hu)
    rw [unitMap_apply, ← map_one (red L M), red_eq] at h
    change algebraMap F L (u.val:F) - 1 ∈ lattice L (M:ℤ) at h
    rw [← map_one (algebraMap F L), ← map_sub, mem_lattice, ord_algebraMap, he,
      one_nsmul] at h
    have hm' : u.val ∈ unitFiltration F (canonicalLocalQuasiCharData F ν).conductor := by
      rw [hν, show M = M-1+1 by omega, mem_unitFiltration_succ_iff_sub_mem_lattice,
        show M-1+1 = M by omega]
      exact (mem_lattice F).mpr h
    change (ν u.val)⁻¹ = 1
    exact inv_eq_one.mpr ((canonicalLocalQuasiCharData F ν).isConductor.trivial _ hm')
  obtain ⟨e,he'⟩ := extend (A := unitFiltration F 0) (B := (R L M)ˣ) (unitMap F L M) t hk
  refine ⟨(MulChar.ofUnitHom e).toMonoidHom, ?_⟩
  intro u
  change MulChar.ofUnitHom e (unitMap F L M u : R L M) = _
  rw [MulChar.ofUnitHom_coe, he']
  exact Units.val_inv_eq_inv_val _

theorem restrict_top (ν : ContinuousQuasiChar F) (η : R L M →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ν u.val:ℂ)⁻¹)
    (u : unitFiltration F (M-1)) : η (base F L M u) = (ν u.val:ℂ)⁻¹ := by
  let u₀ : unitFiltration F 0 := ⟨u.val,unitFiltration_antitone F (Nat.zero_le _) u.property⟩
  have h : base F L M u = (unitMap F L M u₀ : R L M) := by
    rw [base, unitMap_apply]
    exact congrArg (red L M) (Subtype.ext rfl)
  rw [h,hη]

attribute [local instance] fintypeR

set_option maxHeartbeats 600000 in
/-- The transverse sum for the concrete truncated unramified cubic ring.
The extension η may be chosen by `extension`. Only its restriction to
the last subgroup of base units enters the calculation. -/
theorem transverse_sum [Module.Finite F L] [IsGalois F L]
    (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (he : ramificationIndex F L = 1) (g : L ≃ₐ[F] L) (hg : g ≠ 1)
    (ν : ContinuousQuasiChar F) (hν : (canonicalLocalQuasiCharData F ν).conductor = M)
    (η : R L M →* ℂ) (hη : ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ν u.val:ℂ)⁻¹)
    (b : ℕ) (hb : 1 ≤ b) (hm : 2*b ≤ M) :
    let J := jet F L M g hres
    (∑ x ∈ J.ball b, ∑ y ∈ J.ball b, η (J.off x y).det) = (residueCard F:ℂ)^(3*M) := by
  let J := jet F L M g hres
  obtain ⟨u,hu,hne⟩ := (canonicalLocalQuasiCharData F ν).isConductor.exists_ne_one_of_lt
    (r := M-1) (by omega)
  let a : unitFiltration F (M-1) := ⟨u,hu⟩
  obtain ⟨w,hw⟩ := trace_one F L M g hdeg hres he hg
  obtain ⟨z,hz,ht⟩ := J.trace_lift w hw (base F L M a) (fixed F L M g a)
    (base_depth F L M he (by omega) a)
  have hp : J.Primitive η := by
    refine ⟨z,hz,?_⟩
    rw [ht,sub_sub_cancel,restrict_top F L M ν η hη]
    exact fun eq => hne (Units.ext (inv_eq_one.mp eq))
  change (∑ x ∈ J.ball b, ∑ y ∈ J.ball b, η (J.off x y).det) = _
  have hd (x y) : (J.off x y).det = J.det x y := J.split_det x y
  simp_rw [hd]
  exact J.transverse_sum η hp b hb hm

end
end GL3LLC.LocalUnram.DVR
