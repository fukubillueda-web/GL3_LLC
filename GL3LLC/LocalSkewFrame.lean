import GL3LLC.LocalUnramLabel

/-!
# Cubic skew coordinates by descent

In the three splitting coordinates the cyclic automorphism is represented
by a permutation matrix. Conjugation by a matrix of three conjugate rows
identifies the matrices over the base with the equivariant matrices over
the extension. This applies both integrally and after truncation.
-/

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open scoped Matrix

def cycle (B : Type) [CommRing B] : Matrix3 B :=
  !![0,1,0; 0,0,1; 1,0,0]

def diag {B : Type} [CommRing B] (σ : B ≃+* B) (t : B) : Matrix3 B :=
  !![t,0,0; 0,σ t,0; 0,0,σ (σ t)]

def off {B : Type} [CommRing B] (σ : B ≃+* B) (x y : B) : Matrix3 B :=
  !![1, x, σ (σ y); y, 1, σ x; σ (σ x), σ y, 1]

structure Frame (A B : Type) [CommRing A] [CommRing B] where
  i : A →+* B
  inj : Function.Injective i
  σ : B ≃+* B
  cube : ∀ t, σ (σ (σ t)) = t
  fixed : ∀ a, σ (i a) = i a
  desc : ∀ b, σ b = b → ∃ a, i a = b
  V : (Matrix3 B)ˣ
  rows : σ.toRingHom.mapMatrix V.val = cycle B * V.val

namespace Frame

variable {A B : Type} [CommRing A] [CommRing B] (D : Frame A B)

def split : Matrix3 A →+* Matrix3 B where
  toFun X := D.V.val * D.i.mapMatrix X * D.V.inv
  map_one' := by rw [map_one,mul_one, D.V.val_inv]
  map_zero' := by rw [map_zero,mul_zero,zero_mul]
  map_add' X Y := by rw [map_add,mul_add,add_mul]
  map_mul' X Y := by
    rw [map_mul]
    simp only [mul_assoc, ← mul_assoc D.V.inv D.V.val, D.V.inv_val,one_mul]

theorem split_eq (X : Matrix3 A) :
    D.split X = D.V.val * D.i.mapMatrix X * D.V.inv := rfl

theorem split_mul (X : Matrix3 A) : D.split X * D.V.val = D.V.val * D.i.mapMatrix X := by
  rw [split_eq,mul_assoc _ D.V.inv,D.V.inv_val,mul_one]

theorem injective : Function.Injective D.split := by
  intro X Y h
  have h' := congrArg (· * D.V.val) h
  rw [split_mul,split_mul] at h'
  have he := D.V.isUnit.mul_left_cancel h'
  exact Matrix.ext fun i j => D.inj (congrArg (fun m => m i j) he)

theorem trace (X : Matrix3 A) : (D.split X).trace = D.i X.trace := by
  rw [split_eq, Matrix.trace_mul_comm, ← mul_assoc, D.V.inv_val,one_mul,
    AddMonoidHom.map_trace]
  rfl

theorem det (X : Matrix3 A) : (D.split X).det = D.i X.det := by
  rw [split_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    D.V.val_inv, Matrix.det_one,one_mul, RingHom.map_det]

theorem matrix_fixed (X : Matrix3 A) :
    D.σ.toRingHom.mapMatrix (D.i.mapMatrix X) = D.i.mapMatrix X := by
  ext i j
  exact D.fixed (X i j)

def Equivariant (Y : Matrix3 B) :=
  D.σ.toRingHom.mapMatrix Y * cycle B = cycle B * Y

theorem equivariant (X : Matrix3 A) : D.Equivariant (D.split X) := by
  apply D.V.isUnit.mul_right_cancel
  have h := congrArg D.σ.toRingHom.mapMatrix (D.split_mul X)
  rw [map_mul,map_mul,D.rows,D.matrix_fixed] at h
  rw [mul_assoc,h,mul_assoc,mul_assoc,D.split_mul]

theorem descend (Y : Matrix3 B) (h : D.Equivariant Y) : ∃ X, D.split X = Y := by
  let Z := D.V.inv * Y * D.V.val
  have hz : D.V.val * Z = Y * D.V.val := by
    simp only [Z, ← mul_assoc, D.V.val_inv, one_mul]
  have hf : D.σ.toRingHom.mapMatrix Z = Z := by
    have he := congrArg D.σ.toRingHom.mapMatrix hz
    rw [map_mul _ _ Z,map_mul _ Y _,D.rows, ← mul_assoc _ (cycle B), h,mul_assoc (cycle B) Y] at he
    apply (D.V.isUnit.map D.σ.toRingHom.mapMatrix).mul_left_cancel
    rw [D.rows,he,mul_assoc,hz]
  choose f hf' using fun i j => D.desc (Z i j) (congrArg (fun m => m i j) hf)
  let X : Matrix3 A := Matrix.of f
  have he : D.i.mapMatrix X = Z := Matrix.ext hf'
  refine ⟨X,D.V.isUnit.mul_right_cancel ?_⟩
  rw [split_mul,he,hz]

theorem eq_diag (t : B) : D.Equivariant (diag D.σ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,cycle,Matrix.mul_apply,Fin.sum_univ_succ,D.cube]

theorem eq_off (x y : B) : D.Equivariant (off D.σ x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off,cycle,Matrix.mul_apply,Fin.sum_univ_succ,D.cube]

theorem eq_cycle : D.Equivariant (cycle B) := by
  suffices h : D.σ.toRingHom.mapMatrix (cycle B) = cycle B by rw [Equivariant,h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycle]

def mult : B →+* Matrix3 A where
  toFun t := (D.descend _ (D.eq_diag t)).choose
  map_one' := by
    apply D.injective
    rw [(D.descend _ (D.eq_diag 1)).choose_spec,map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_zero' := by
    apply D.injective
    rw [(D.descend _ (D.eq_diag 0)).choose_spec,map_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_add' a b := by
    apply D.injective
    rw [(D.descend _ (D.eq_diag _)).choose_spec,map_add,
      (D.descend _ (D.eq_diag _)).choose_spec,(D.descend _ (D.eq_diag _)).choose_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  map_mul' a b := by
    apply D.injective
    rw [(D.descend _ (D.eq_diag _)).choose_spec,map_mul,
      (D.descend _ (D.eq_diag _)).choose_spec,(D.descend _ (D.eq_diag _)).choose_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_succ]

theorem split_mult (t : B) : D.split (D.mult t) = diag D.σ t :=
  (D.descend _ (D.eq_diag t)).choose_spec

theorem mult_injective : Function.Injective D.mult := by
  intro t u h
  have he := congrArg D.split h
  rw [split_mult,split_mult] at he
  exact congrArg (fun m => m 0 0) he

def twist : Matrix3 A := (D.descend _ D.eq_cycle).choose

theorem split_twist : D.split D.twist = cycle B := (D.descend _ D.eq_cycle).choose_spec

def cross (x y : B) : Matrix3 A := (D.descend _ (D.eq_off x y)).choose

theorem split_cross (x y : B) : D.split (D.cross x y) = off D.σ x y :=
  (D.descend _ (D.eq_off x y)).choose_spec

theorem shape (X : Matrix3 A) :
    let Y := D.split X
    Y = !![Y 0 0, Y 0 1, Y 0 2;
           D.σ (Y 0 2), D.σ (Y 0 0), D.σ (Y 0 1);
           D.σ (D.σ (Y 0 1)), D.σ (D.σ (Y 0 2)), D.σ (D.σ (Y 0 0))] := by
  have h (i j : Fin 3) := congrArg (fun m => m i j) (D.equivariant X)
  have h₁ := h 0 0
  have h₂ := h 0 1
  have h₃ := h 0 2
  have h₄ := h 1 0
  have h₅ := h 1 1
  have h₆ := h 1 2
  simp [cycle,Matrix.mul_apply,Fin.sum_univ_succ] at h₁ h₂ h₃ h₄ h₅ h₆
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆]

theorem decompose (X : Matrix3 A) :
    X = D.mult (D.split X 0 0) + D.mult (D.split X 0 1) * D.twist +
      D.mult (D.split X 0 2) * D.twist^2 := by
  apply D.injective
  rw [map_add,map_add,map_mul,map_mul,map_pow,D.split_twist,
    D.split_mult,D.split_mult,D.split_mult]
  refine (D.shape X).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,cycle,pow_two]

theorem of_diagonal (X : Matrix3 A) (h : ∀ i j, i ≠ j → D.split X i j = 0) :
    X = D.mult (D.split X 0 0) := by
  have he := D.decompose X
  rw [h 0 1 (by decide),h 0 2 (by decide),map_zero,zero_mul,zero_mul,add_zero,add_zero] at he
  exact he

theorem mult_scalar (z : A) : D.mult (D.i z) = z • (1:Matrix3 A) := by
  apply D.injective
  have hs : D.i.mapMatrix (z • (1:Matrix3 A)) = D.i z • (1:Matrix3 B) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [split_mult,split_eq,hs,Matrix.mul_smul,Matrix.smul_mul,mul_one,D.V.val_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,D.fixed]

def embed : Bˣ →* (Matrix3 A)ˣ := Units.map D.mult.toMonoidHom

theorem split_embed (t : Bˣ) : D.split (D.embed t).val = diag D.σ t := D.split_mult t

theorem embed_injective : Function.Injective D.embed :=
  fun _ _ h => Units.ext (D.mult_injective (congrArg Units.val h))

theorem mult_unit (b : B) (hb : IsUnit (D.mult b)) : IsUnit b := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (hb.map D.split)
  rw [split_mult, diag,Matrix.det_fin_three] at h
  simp at h
  exact h

theorem unit_of_diagonal (X : (Matrix3 A)ˣ)
    (h : ∀ i j, i ≠ j → D.split X.val i j = 0) :
    ∃ t, D.embed t = X := by
  have he := D.of_diagonal X.val h
  have hu := D.mult_unit _ (he ▸ X.isUnit : IsUnit (D.mult (D.split X.val 0 0)))
  exact ⟨hu.unit, Units.ext he.symm⟩

end Frame
end
end GL3LLC.LocalUnram.Skew

