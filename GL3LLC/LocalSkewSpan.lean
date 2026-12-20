import GL3LLC.LocalSkewScalar

/-!
# Integral transverse coordinates on the scalar locus

Divide a matrix on the left by the torus element read off from its
first split diagonal entry. The two free off-diagonal entries of the
quotient have exactly the required congruence depths.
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

variable (hm : 0 < M) (d : ℕ) (hd : d ≤ M)

omit [IsGalois F L] in
theorem proj_off {x y : R L M} (hx : d ≤ depth L M x) (hy : d ≤ depth L M y) :
    (proj L M d hd).mapMatrix (off σ₁ x y) = 1 := by
  have h (z : R L M) (hz : d ≤ depth L M z) :
      proj L M d hd (σ₁ z) = 0 := (proj_zero L M d hd _).mpr
        (by rw [sigma_depth]; exact hz)
  have h₂ (z : R L M) (hz : d ≤ depth L M z) :
      proj L M d hd (σ₁ (σ₁ z)) = 0 := h _ (by rw [sigma_depth]; exact hz)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off,h x hx,h y hy,h₂ x hx,h₂ y hy,
      (proj_zero L M d hd x).mpr hx,(proj_zero L M d hd y).mpr hy]

theorem cross_proj {x y : R L M} (hx : d ≤ depth L M x) (hy : d ≤ depth L M y) :
    (proj F M d hd).mapMatrix ((D₁).cross x y) = 1 := by
  apply (frame F L d g hdeg hres he hg).injective
  rw [map_one, ← split_proj F L M g hdeg hres he hg d hd,Frame.split_cross]
  exact proj_off F L M g d hd hx hy

include hm in
theorem cross_unit {x y : R L M} (hx : 1 ≤ depth L M x) (hy : 1 ≤ depth L M y) :
    IsUnit ((D₁).cross x y) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (isUnit_iff F M hm _).mpr
  let a := ((D₁).cross x y).det
  have h : proj F M 1 hm a = 1 := by
    rw [show a = ((D₁).cross x y).det from rfl,RingHom.map_det,cross_proj F L M g hdeg hres he hg 1 hm hx hy,
      Matrix.det_one]
  have ht : residue F M hm a = 1 := by
    obtain ⟨z,hz⟩ := CloseFields.reduce_surjective F M a
    rw [← hz] at h ⊢
    change red F 1 z = 1 at h
    rw [← map_one (red F 1),red_eq] at h
    change residueMap F z = 1
    rw [← map_one (residueMap F), ← sub_eq_zero,← map_sub,residueMap_eq_zero_iff]
    exact h
  exact ht.trans_ne one_ne_zero

theorem off_level (X : GM F M) (x y : R L M) (h : (D₁).split X.val = off σ₁ x y) :
    X ∈ level F L M d hd D₁ ↔ d ≤ depth L M x ∧ d ≤ depth L M y := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := (level_iff F L M d hd D₁ X).mp hh
    rw [split_iff F L M g hdeg hres he hg,h,Frame.split_embed] at hu
    constructor
    · apply (proj_zero L M d hd x).mp
      have heq := congrArg (fun m => m 0 1) hu.symm
      simpa [diag,off] using heq
    · apply (proj_zero L M d hd y).mp
      have heq := congrArg (fun m => m 1 0) hu.symm
      simpa [diag,off] using heq
  · rintro ⟨hx,hy⟩
    apply principal_mem
    rw [principal,MonoidHom.mem_ker,← map_one (reduction F M d hd),
      split_iff F L M g hdeg hres he hg,h,proj_off F L M g d hd hx hy]
    simp

theorem level_scalar_one (X : GM F M) (c : kˣ) (h : ScalarAt F M hm X c) :
    X ∈ level F L M 1 hm D₁ := by
  refine (level_iff F L M 1 hm D₁ _).mpr ⟨central F L M he (unitLift F M c),?_⟩
  rw [embed_central]
  exact ((scalar_iff F M hm X c).mp h).symm

theorem shape_one {X : GM F M} (h : (D₁).split X.val 0 0 = 1) :
    (D₁).split X.val = off σ₁ ((D₁).split X.val 0 1) ((D₁).split X.val 1 0) := by
  have hs := (D₁).shape X.val
  have hv := congrArg (fun m => m 1 0) hs
  change (D₁).split X.val 1 0 = σ₁ ((D₁).split X.val 0 2) at hv
  refine hs.trans ?_
  rw [hv,h]
  change !![1,_,_; σ₁ _,σ₁ 1,σ₁ _; σ₁ (σ₁ _),σ₁ (σ₁ _),σ₁ (σ₁ 1)] = _
  rw [off,cube₁ F L M g hdeg,map_one,map_one]

theorem span (X : GM F M) (hX : X ∈ level F L M d hd D₁)
    (c : kˣ) (hc : ScalarAt F M hm X c) :
    ∃ t : (R L M)ˣ, residue L M hm t = c₁ (c:k) ∧
    ∃ x y, max 1 d ≤ depth L M x ∧ max 1 d ≤ depth L M y ∧
      X.val = (D₁).mult t * (D₁).cross x y := by
  let a := (D₁).split X.val 0 0
  have ha : residue L M hm a = c₁ (c:k) := by
    have h := congrArg (fun m => m 0 0)
      ((split_scalar F L M g hdeg hres he hg hm X c).mp hc)
    simpa [a] using h
  have hu : IsUnit a := (isUnit_iff L M hm _).mpr
    (ha.trans_ne ((map_ne_zero c₁).mpr c.ne_zero))
  let t := hu.unit
  let Y := ((D₁).embed t)⁻¹ * X
  have hone : (D₁).split Y.val 0 0 = 1 := by
    unfold Y
    rw [← map_inv,Units.val_mul,map_mul,Frame.split_embed]
    change (diag (D₁).σ (t⁻¹:(R L M)ˣ) * (D₁).split X.val) 0 0 = 1
    simp only [diag,Matrix.mul_apply,Fin.sum_univ_succ]
    simpa [diag,Matrix.mul_apply,Fin.sum_univ_succ] using
      (show (((t⁻¹:(R L M)ˣ):R L M) * (D₁).split X.val 0 0 = 1) from t.inv_val)
  let x := (D₁).split Y.val 0 1
  let y := (D₁).split Y.val 1 0
  have hv : (D₁).split Y.val = off σ₁ x y := shape_one F L M g hdeg hres he hg hone
  have hdept (b : ℕ) (hb : b ≤ M) (h : X ∈ level F L M b hb D₁) :
      b ≤ depth L M x ∧ b ≤ depth L M y :=
    (off_level F L M g hdeg hres he hg b hb Y x y hv).mp
      ((level F L M b hb D₁).mul_mem
        ((level F L M b hb D₁).inv_mem (embed_mem F L M b hb D₁ t)) h)
  obtain ⟨h₁,h₂⟩ := hdept 1 hm (level_scalar_one F L M g hdeg hres he hg hm X c hc)
  obtain ⟨h₃,h₄⟩ := hdept d hd hX
  refine ⟨t,ha,x,y,max_le h₁ h₃,max_le h₂ h₄,?_⟩
  have heq : Y.val = (D₁).cross x y :=
    (D₁).injective (hv.trans ((D₁).split_cross x y).symm)
  rw [← heq]
  exact congrArg Units.val (mul_inv_cancel_left ((D₁).embed t) X).symm

end
end GL3LLC.LocalUnram.Skew

