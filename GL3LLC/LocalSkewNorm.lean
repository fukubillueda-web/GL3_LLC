import GL3LLC.LocalSkewTorus

/-!
# Characters and extended twists on the concrete truncated rings

Inverse characters descend by their conductor. The extension of the
inverse base twist evaluates a split determinant as the original twist
of the determinant over the base.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (M : ℕ) (g : L ≃ₐ[F] L) (hdeg : Module.finrank F L = 3)
  (hres : residueDegree F L = 3) (he : ramificationIndex F L = 1) (hg : g ≠ 1)

local notation "O" => ringOfIntegers
local notation "ι" => algebraMap (ringOfIntegers F) (ringOfIntegers L)
local notation "σ₀" => galoisIntegerEquiv F L g
local notation "σ₁" => sigma F L M g

local notation "D₀" => integral F L g hdeg hres hg
local notation "D₁" => frame F L M g hdeg hres he hg
local notation "ι₁" => baseMap F L M he


variable (hm : 0 < M)
  (ξ : ContinuousQuasiChar F) (hξ : (canonicalLocalQuasiCharData F ξ).conductor ≤ M)

def unitValue (u : (O F)ˣ) := (ξ ((unitGroupMulEquivRingOfIntegers F).symm u).val:ℂ)⁻¹

include hξ in
theorem unitValue_eq (u v : (O F)ˣ) (h : red F M u = red F M v) :
    unitValue F ξ u = unitValue F ξ v := by
  have he : unitFiltrationQuotientMk F (Nat.zero_le M) ((unitGroupMulEquivRingOfIntegers F).symm u) =
      unitFiltrationQuotientMk F (Nat.zero_le M) ((unitGroupMulEquivRingOfIntegers F).symm v) := by
    rw [unitFiltrationQuotientMk_eq_mk_iff_congruentAtDepth]
    exact (red_eq F M u v).mp h
  rw [unitFiltrationQuotientMk_eq_mk_iff] at he
  have hh := (canonicalLocalQuasiCharData F ξ).isConductor.trivial _
    (unitFiltration_antitone F hξ he)
  change ξ (_ / _) = 1 at hh
  rw [map_div, div_eq_one] at hh
  rw [unitValue,unitValue,hh]

def inverse : (R F M)ˣ →* ℂ where
  toFun u := unitValue F ξ (liftUnit F M hm u)
  map_one' := by
    rw [unitValue_eq F M ξ hξ _ 1 (by rw [red_unit,Units.val_one,Units.val_one,map_one])]
    simp [unitValue]
  map_mul' u v := by
    rw [unitValue_eq F M ξ hξ _ (liftUnit F M hm u * liftUnit F M hm v)
      (by rw [Units.val_mul,map_mul,red_unit,red_unit,red_unit,Units.val_mul])]
    simp [unitValue,mul_comm]

theorem inverse_red (u : (O F)ˣ) (a : (R F M)ˣ) (h : red F M u = a.val) :
    inverse F M hm ξ hξ a = unitValue F ξ u :=
  unitValue_eq F M ξ hξ _ _ ((red_unit F M hm a).trans h.symm)

def determinant : GM F M →* ℂ :=
  (inverse F M hm ξ hξ).comp Matrix.GeneralLinearGroup.det

theorem determinant_red (u : (O F)ˣ) (a : GM F M) (h : red F M u = a.val.det) :
    determinant F M hm ξ hξ a = unitValue F ξ u :=
  inverse_red F M hm ξ hξ u _ h

theorem determinant_split (η : R L M →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ξ u.val:ℂ)⁻¹) (X : GM F M) :
    determinant F M hm ξ hξ X = η ((D₁).split X.val).det := by
  let a := Matrix.GeneralLinearGroup.det X
  let b := liftUnit F M hm a
  have hb : red F M b = X.val.det := red_unit F M hm a
  rw [determinant_red F M hm ξ hξ b X hb,Frame.det]
  let u := (unitGroupMulEquivRingOfIntegers F).symm b
  have heq : (unitMap F L M u : R L M) = (D₁).i X.val.det := by
    rw [unitMap_apply,← hb]
    change red L M (ι (unitGroupMulEquivRingOfIntegers F u : O F)) = ι₁ (red F M b)
    rw [base_red,show unitGroupMulEquivRingOfIntegers F u = b from MulEquiv.apply_symm_apply _ _]
  rw [← heq,hη]
  rfl

include hdeg hg in
theorem norm_twist (η : R L M →* ℂ)
    (hη : ∀ u : unitFiltration F 0, η (unitMap F L M u) = (ξ u.val:ℂ)⁻¹)
    (u : (O L)ˣ) :
    η (red L M u * σ₁ (red L M u) * σ₁ (σ₁ (red L M u))) =
      unitValue L ξ.compNorm u := by
  letI := ringOfIntegers_moduleFinite F L
  letI := ringOfIntegers_isIntegralClosure F L
  let b := Units.map (Algebra.intNorm (O F) (O L)) u
  let v := (unitGroupMulEquivRingOfIntegers F).symm b
  have hv : Units.map (Algebra.norm F) ((unitGroupMulEquivRingOfIntegers L).symm u).val =
      v.val := by
    apply Units.ext
    exact (coe_integralNorm F L u.val).symm
  have heq : (unitMap F L M v : R L M) =
      red L M u * σ₁ (red L M u) * σ₁ (σ₁ (red L M u)) := by
    rw [unitMap_apply,show unitGroupMulEquivRingOfIntegers F v = b from MulEquiv.apply_symm_apply _ _]
    change red L M (ι (integralNorm F L u)) = _
    rw [norm_form F L g hdeg hg,map_mul,map_mul,sigma_red,sigma_red]
    rfl
  rw [← heq,hη,unitValue,ContinuousQuasiChar.compNorm_apply,hv]

end
end GL3LLC.LocalUnram.Skew

