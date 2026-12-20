import GL3LLC.SegmentData

/-!
# Upper block parabolics in GL₃

Each predicate specifies the diagonal blocks of a matrix and forces
the entries below the block diagonal to vanish. The normalizing factor
for induction is the square root of the corresponding modulus.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable {F : Type} [Field F]

def borel (d : Fˣ × Fˣ × Fˣ) (p : Group3 F) : Prop :=
  p.val 1 0 = 0 ∧ p.val 2 0 = 0 ∧ p.val 2 1 = 0 ∧
  p.val 0 0 = (d.1 : F) ∧ p.val 1 1 = (d.2.1 : F) ∧ p.val 2 2 = (d.2.2 : F)

def upper21 (d : RankTwo.Group2 F × Fˣ) (p : Group3 F) : Prop :=
  p.val 2 0 = 0 ∧ p.val 2 1 = 0 ∧
  p.val 0 0 = d.1.val 0 0 ∧ p.val 0 1 = d.1.val 0 1 ∧
  p.val 1 0 = d.1.val 1 0 ∧ p.val 1 1 = d.1.val 1 1 ∧ p.val 2 2 = (d.2 : F)

def upper12 (d : Fˣ × RankTwo.Group2 F) (p : Group3 F) : Prop :=
  p.val 1 0 = 0 ∧ p.val 2 0 = 0 ∧ p.val 0 0 = (d.1 : F) ∧
  p.val 1 1 = d.2.val 0 0 ∧ p.val 1 2 = d.2.val 0 1 ∧
  p.val 2 1 = d.2.val 1 0 ∧ p.val 2 2 = d.2.val 1 1

theorem borel_det {d : Fˣ × Fˣ × Fˣ} {p : Group3 F} (h : borel d p) :
    Matrix.GeneralLinearGroup.det p = d.1 * d.2.1 * d.2.2 := by
  obtain ⟨h10, h20, h21, h00, h11, h22⟩ := h
  apply Units.ext
  change p.val.det = (d.1 : F) * (d.2.1 : F) * (d.2.2 : F)
  simp [Matrix.det_fin_three, h10, h20, h21, h00, h11, h22]

theorem upper21_det {d : RankTwo.Group2 F × Fˣ} {p : Group3 F} (h : upper21 d p) :
    Matrix.GeneralLinearGroup.det p = Matrix.GeneralLinearGroup.det d.1 * d.2 := by
  obtain ⟨h20, h21, h00, h01, h10, h11, h22⟩ := h
  apply Units.ext
  change p.val.det = d.1.val.det * (d.2 : F)
  simp [Matrix.det_fin_three, Matrix.det_fin_two, h20, h21, h00, h01, h10, h11, h22, sub_mul]

theorem upper12_det {d : Fˣ × RankTwo.Group2 F} {p : Group3 F} (h : upper12 d p) :
    Matrix.GeneralLinearGroup.det p = d.1 * Matrix.GeneralLinearGroup.det d.2 := by
  obtain ⟨h10, h20, h00, h11, h12, h21, h22⟩ := h
  apply Units.ext
  change p.val.det = (d.1 : F) * d.2.val.det
  simp [Matrix.det_fin_three, Matrix.det_fin_two, h10, h20, h00, h11, h12, h21, h22,
    mul_sub, mul_assoc]

theorem borel_scalar (t : Fˣ) :
    borel (t, t, t) (Units.map (algebraMap F (Mat F)).toMonoidHom t) := by
  simp [borel, Matrix.algebraMap_matrix_apply]

theorem upper21_scalar (t : Fˣ) :
    upper21 (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t, t)
      (Units.map (algebraMap F (Mat F)).toMonoidHom t) := by
  simp [upper21, Matrix.algebraMap_matrix_apply]

theorem upper12_scalar (t : Fˣ) :
    upper12 (t, Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t)
      (Units.map (algebraMap F (Mat F)).toMonoidHom t) := by
  simp [upper12, Matrix.algebraMap_matrix_apply]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The factor |x/z| for the Borel with diagonal (x,y,z). -/
def halfBorel (d : Fˣ × Fˣ × Fˣ) : ℂ :=
  (residueCard F : ℂ) ^ (-(unitOrder F d.1 : ℂ) + (unitOrder F d.2.2 : ℂ))

/-- The factor |det A|^(1/2) |z|⁻¹ for the partition 2+1. -/
def half21 (d : RankTwo.Group2 F × Fˣ) : ℂ :=
  (residueCard F : ℂ) ^
    (-(unitOrder F (Matrix.GeneralLinearGroup.det d.1) : ℂ) / 2 + (unitOrder F d.2 : ℂ))

/-- The factor |x| |det A|^(-1/2) for the partition 1+2. -/
def half12 (d : Fˣ × RankTwo.Group2 F) : ℂ :=
  (residueCard F : ℂ) ^
    (-(unitOrder F d.1 : ℂ) + (unitOrder F (Matrix.GeneralLinearGroup.det d.2) : ℂ) / 2)

private theorem order_det_scalar_two (t : Fˣ) :
    unitOrder F (Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t)) = 2 * unitOrder F t := by
  have hd : Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t) = t ^ 2 := by
    apply Units.ext
    change Matrix.det (algebraMap F (RankTwo.Mat F) (t : F)) = ↑(t ^ 2)
    simp [Algebra.algebraMap_eq_smul_one]
  apply WithTop.coe_injective (α := ℤ)
  rw [hd, ← ord_coe_eq_unitOrder, pow_two, Units.val_mul, ord_mul, ord_coe_eq_unitOrder,
    two_mul, WithTop.coe_add]

@[simp] theorem halfBorel_scalar (t : Fˣ) : halfBorel (t, t, t) = 1 := by
  simp [halfBorel]

@[simp] theorem half21_scalar (t : Fˣ) :
    half21 (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t, t) = 1 := by
  simp only [half21, order_det_scalar_two, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  exact Complex.cpow_zero _

@[simp] theorem half12_scalar (t : Fˣ) :
    half12 (t, Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t) = 1 := by
  simp only [half12, order_det_scalar_two, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  exact Complex.cpow_zero _

end
end GL3LLC.Full
