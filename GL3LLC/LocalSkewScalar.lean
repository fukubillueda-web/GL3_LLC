import GL3LLC.LocalSkewLevel

/-!
# Scalar residues and the embedded torus

The center times the principal units of the torus consists of the
units with scalar residue. This description is invariant under conjugation.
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

local notation "k" => ResidueField F
local notation "l" => ResidueField L
local notation "c₁" => algebraMap (ResidueField F) (ResidueField L)


variable (hm : 0 < M)

def unitLift (c : kˣ) : (R F M)ˣ :=
  Units.map (red F M).toMonoidHom (teichmullerUnits F c)

theorem residue_lift (c : kˣ) :
    residue F M hm (unitLift F M c) = (c:k) := by
  change residue F M hm (red F M (teichmuller F c)) = _
  rw [residue_red,residueMap_teichmuller]

def center (z : (R F M)ˣ) : GM F M where
  val := z.val • (1:Matrix3 (R F M))
  inv := z.inv • (1:Matrix3 (R F M))
  val_inv := by rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,z.val_inv,one_smul]
  inv_val := by rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,z.inv_val,one_smul]

theorem center_comm (z : (R F M)ˣ) (X : GM F M) : center F M z * X = X * center F M z := by
  apply Units.ext
  change (z.val • (1:Matrix3 (R F M))) * X.val = X.val * (z.val • (1:Matrix3 (R F M)))
  rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

def central (z : (R F M)ˣ) : (R L M)ˣ := Units.map (ι₁).toMonoidHom z

theorem embed_central (z : (R F M)ˣ) : (D₁).embed (central F L M he z) = center F M z :=
  Units.ext ((D₁).mult_scalar z.val)

omit [Module.Finite F L] in
theorem residue_base (z : R F M) :
    residue L M hm (ι₁ z) = c₁ (residue F M hm z) := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective F M z
  change residue L M hm (ι₁ (red F M x)) = c₁ (residue F M hm (red F M x))
  rw [base_red,residue_red,residue_red]
  exact (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation L) x).symm

omit [Module.Finite F L] in
theorem residue_central (c : kˣ) :
    residue L M hm (central F L M he (unitLift F M c)) = c₁ (c:k) := by
  change residue L M hm (ι₁ (unitLift F M c)) = _
  rw [residue_base,residue_lift]

def ScalarAt (X : GM F M) (c : kˣ) :=
  (residue F M hm).mapMatrix X.val = (c:k) • (1:Matrix3 k)

theorem center_scalar (c : kˣ) : ScalarAt F M hm (center F M (unitLift F M c)) c := by
  change (residue F M hm).mapMatrix ((unitLift F M c).val • (1:Matrix3 (R F M))) = _
  ext i j
  by_cases h : i = j <;> simp [h,residue_lift]

theorem scalar_iff (X : GM F M) (c : kˣ) :
    ScalarAt F M hm X c ↔ reduction F M 1 hm X =
      reduction F M 1 hm (center F M (unitLift F M c)) := by
  rw [reduction_one,show (residue F M hm).mapMatrix (center F M (unitLift F M c)).val = _
    from center_scalar F M hm c]
  rfl

theorem conj_scalar (a X : GM F M) (c : kˣ) :
    ScalarAt F M hm (a*X*a⁻¹) c ↔ ScalarAt F M hm X c := by
  rw [scalar_iff,scalar_iff,map_mul,map_mul,map_inv, ← mul_left_inj
    ((reduction F M 1 hm a)),inv_mul_cancel_right,
    ← map_mul _ (center F M _) a,center_comm,map_mul,mul_right_inj]

theorem split_residue (X Y : GM F M) :
    reduction F M 1 hm X = reduction F M 1 hm Y ↔
      (residue L M hm).mapMatrix ((D₁).split X.val) =
        (residue L M hm).mapMatrix ((D₁).split Y.val) := by
  rw [split_iff F L M g hdeg hres he hg]
  have h (a b : R L M) : proj L M 1 hm a = proj L M 1 hm b ↔
      residue L M hm a = residue L M hm b := by
    obtain ⟨a,rfl⟩ := CloseFields.reduce_surjective L M a
    obtain ⟨b,rfl⟩ := CloseFields.reduce_surjective L M b
    change red L 1 a = red L 1 b ↔ residueMap L a = residueMap L b
    rw [red_eq, ← sub_eq_zero (a := residueMap L a),← map_sub,residueMap_eq_zero_iff]
    rfl
  exact ⟨fun eq => Matrix.ext fun i j => (h _ _).mp (congrArg (fun U => U i j) eq),
    fun eq => Matrix.ext fun i j => (h _ _).mpr (congrArg (fun U => U i j) eq)⟩

theorem split_center (z : (R F M)ˣ) :
    (D₁).split (center F M z).val = (ι₁ z.val) • (1:Matrix3 (R L M)) := by
  rw [← embed_central F L M g hdeg hres he hg,Frame.split_embed]
  change diag (D₁).σ ((D₁).i z.val) = (D₁).i z.val • (1:Matrix3 (R L M))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Frame.fixed]

theorem split_scalar (X : GM F M) (c : kˣ) :
    ScalarAt F M hm X c ↔ (residue L M hm).mapMatrix ((D₁).split X.val) =
      (c₁ (c:k)) • (1:Matrix3 l) := by
  rw [scalar_iff,split_residue F L M g hdeg hres he hg,split_center]
  suffices h : (residue L M hm).mapMatrix ((ι₁ (unitLift F M c).val) • (1:Matrix3 (R L M))) =
      c₁ (c:k) • (1:Matrix3 l) by rw [h]
  ext i j
  by_cases h : i = j <;> simp [h,residue_base,residue_lift]

omit [IsGalois F L] in
theorem residue_sigma {x y : R L M} (h : residue L M hm x = residue L M hm y) :
    residue L M hm (σ₁ x) = residue L M hm (σ₁ y) := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  obtain ⟨y,rfl⟩ := CloseFields.reduce_surjective L M y
  change residue L M hm (σ₁ (red L M x)) = residue L M hm (σ₁ (red L M y))
  rw [sigma_red,sigma_red,residue_red,residue_red]
  exact congrArg (galoisResidueAction F L g) h

theorem embed_scalar (t : (R L M)ˣ) (c : kˣ) :
    ScalarAt F M hm ((D₁).embed t) c ↔ residue L M hm t = c₁ (c:k) := by
  rw [split_scalar F L M g hdeg hres he hg,Frame.split_embed]
  constructor
  · intro eq
    have h := congrArg (fun U => U 0 0) eq
    simpa [diag] using h
  · intro h
    have hs {x : R L M} (hx : residue L M hm x = c₁ (c:k)) :
        residue L M hm (σ₁ x) = c₁ (c:k) := by
      have he' := residue_sigma F L M g hm (hx.trans (residue_central F L M he hm c).symm)
      change residue L M hm (σ₁ x) = residue L M hm (σ₁ (ι₁ (unitLift F M c))) at he'
      rw [base_fixed,residue_base,residue_lift] at he'
      exact he'
    change (residue L M hm).mapMatrix (diag σ₁ t) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,h,hs h,hs (hs h)]

end
end GL3LLC.LocalUnram.Skew

