import GL3LLC.CloseRestriction
import GL3LLC.AutomorphicNormalizingTwist
import GL3LLC.MixedCorrespondence

/-!
# Removing the uniformizer normalization across close fields

Paired unramified twists modify matching scalar actions by the same
cube. They also preserve the admissible range of twisting characters.
This lets us pass from a comparison on normalized classes to one on
every class of the given prime-to-three Swan conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open RankThree GodementJacquet

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)

/-- Equality of scalar actions and of twisted factors in the full
window of the pointed comparison. -/
def AutoFactors (a : AutoClass F) (b : AutoClass L) : Prop :=
  (∀ x y z, C.Rel x y → (a.ScalarAt x z ↔ b.ScalarAt y z)) ∧
  ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData L),
    ψ.conductor = -1 → φ.conductor = -1 → C.CompatibleAdd ψ φ →
    ∀ (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar L),
      (canonicalLocalQuasiCharData F ν).conductor ≤ n →
      (canonicalLocalQuasiCharData L η).conductor ≤ n → C.Compatible ν η →
      ∀ s : ℂ, (a.twist ν).eps ψ s = (b.twist η).eps φ s

private theorem scalarAt_untwist (a : AutoClass F) (μ : ContinuousQuasiChar F)
    (x : Fˣ) (z : ℂˣ) (h : (a.twist μ).ScalarAt x z) :
    a.ScalarAt x ((μ x ^ 3)⁻¹ * z) := by
  intro A hA v
  have he := h (A.twist μ) (by rw [Auto.cls_twist, hA]) v
  let g := Units.map (algebraMap F (Mat F)).toMonoidHom x
  have hd : Matrix.GeneralLinearGroup.det g = x ^ 3 := by
    apply Units.ext
    change Matrix.det (algebraMap F (Mat F) (x:F)) = ↑(x ^ 3)
    simp [Algebra.algebraMap_eq_smul_one]
  change twist F A.rep μ g v = (z : ℂ) • v at he
  rw [twist_apply, hd, map_pow] at he
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_smul, ← he,
    inv_smul_smul₀ (Units.ne_zero _)]

theorem scalarAt_twist_iff (a : AutoClass F) (μ : ContinuousQuasiChar F)
    (x : Fˣ) (z : ℂˣ) :
    (a.twist μ).ScalarAt x z ↔ a.ScalarAt x ((μ x ^ 3)⁻¹ * z) := by
  refine ⟨scalarAt_untwist a μ x z, fun h => ?_⟩
  have he := scalarAt_untwist (a.twist μ) μ⁻¹ x ((μ x ^ 3)⁻¹ * z)
    (by rwa [AutoClass.twist_cancel])
  simpa only [show μ⁻¹ x = (μ x)⁻¹ from rfl, inv_pow,inv_inv,mul_inv_cancel_left] using he

private theorem conductor_mul_unramified (μ ν : ContinuousQuasiChar F)
    (hμ : ∀ u ∈ unitGroup F, μ u = 1)
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n) :
    (canonicalLocalQuasiCharData F (μ * ν)).conductor ≤ n := by
  apply ((canonicalLocalQuasiCharData F (μ * ν)).trivialOnUnitFiltration_iff n).mp
  intro u hu
  change μ u * ν u = 1
  rw [hμ u (unitFiltration_le_unitGroup F n hu), one_mul]
  exact ((canonicalLocalQuasiCharData F ν).trivialOnUnitFiltration_iff n).mpr hν u hu

theorem autoFactors_twist {a : AutoClass F} {b : AutoClass L} (h : C.AutoFactors a b)
    (μ : ContinuousQuasiChar F) (η : ContinuousQuasiChar L)
    (hμ : ∀ u ∈ unitGroup F, μ u = 1) (hη : ∀ u ∈ unitGroup L, η u = 1)
    (hc : C.Compatible μ η) : C.AutoFactors (a.twist μ) (b.twist η) := by
  constructor
  · intro x y z hxy
    rw [scalarAt_twist_iff, scalarAt_twist_iff, hc x y hxy]
    exact h.1 x y _ hxy
  · intro ψ φ hψ hφ hadd ν ξ hν hξ hνξ s
    rw [AutoClass.twist_twist, AutoClass.twist_twist]
    apply h.2 ψ φ hψ hφ hadd _ _ (conductor_mul_unramified μ ν hμ hν)
      (conductor_mul_unramified η ξ hη hξ) _ s
    intro x y hxy
    exact congrArg₂ (· * ·) (hc x y hxy) (hνξ x y hxy)

theorem unnormalize [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]
    (hn : 0 < n) (m : ℕ) (hp : ¬ 3 ∣ m)
    (e : NormalizedAuto C.leftUnit m ≃ NormalizedAuto C.rightUnit m)
    (he : ∀ x, C.AutoFactors x.val (e x).val) (a : AutoClass F) (ha : a.swan = m) :
    ∃ (x : NormalizedAuto C.leftUnit m) (μ : ContinuousQuasiChar F) (η : ContinuousQuasiChar L),
      (∀ u ∈ unitGroup F, μ u = 1) ∧ (∀ u ∈ unitGroup L, η u = 1) ∧
      C.Compatible μ η ∧ a = x.val.twist μ ∧ ((e x).val.twist η).swan = m ∧
      C.AutoFactors a ((e x).val.twist η) := by
  obtain ⟨ν,hν,hs,hπ⟩ := a.prime_normalize (by rwa [ha]) (ringChar.eq _ 3)
    C.leftUnit C.ord_leftUnit
  let x : NormalizedAuto C.leftUnit m := ⟨a.twist ν,hs.trans ha,hπ⟩
  have hμ : ∀ u ∈ unitGroup F, ν⁻¹ u = 1 := by
    intro u hu
    change (ν u)⁻¹ = 1
    rw [hν u hu,inv_one]
  have hzero : (canonicalLocalQuasiCharData F ν⁻¹).conductor = 0 :=
    (canonicalLocalQuasiCharData F ν⁻¹).conductor_eq_zero_iff_trivialOnUnitGroup.mpr hμ
  obtain ⟨η,hη,hc⟩ := C.exists_compatible hn ν⁻¹ (by omega)
  have hu : ∀ u ∈ unitGroup L, η u = 1 :=
    (canonicalLocalQuasiCharData L η).conductor_eq_zero_iff_trivialOnUnitGroup.mp (hη.trans hzero)
  have hx : a = x.val.twist ν⁻¹ := (a.twist_cancel ν).symm
  refine ⟨x,ν⁻¹,η,hμ,hu,hc,hx,?_,?_⟩
  · have hb := (e x).property.1
    exact ((e x).val.prime_swan_unramified (by rwa [hb]) (ringChar.eq _ 3) η hu).trans hb
  · rw [hx]
    exact C.autoFactors_twist (he x) ν⁻¹ η hμ hu hc

end GL3LLC.CloseFields.Proximity
