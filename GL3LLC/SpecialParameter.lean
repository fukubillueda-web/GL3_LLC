import GL3LLC.WeilDeligne
import GL3LLC.SpecialWeights

/-!
# Special Weil–Deligne parameters of a character

The Weil action is diagonal in the point basis. The shift carries each
basis line to the next one and kills the last line. This realizes the
special block and its twists on the same complex vector space.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Diagonal

variable {ι : Type}

/-- The diagonal endomorphism with entries `d`. -/
def diagEnd (d : ι → ℂ) : Module.End ℂ (ι → ℂ) where
  toFun v j := d j * v j
  map_add' x y := by ext j; exact mul_add _ _ _
  map_smul' a v := by ext j; exact mul_left_comm _ _ _

@[simp] theorem diagEnd_apply (d v : ι → ℂ) (j : ι) :
    diagEnd d v j = d j * v j := rfl

variable [Fintype ι]

theorem diagEnd_basis (d : ι → ℂ) (i : ι) :
    diagEnd d (Pi.basisFun ℂ ι i) = d i • Pi.basisFun ℂ ι i := by
  classical
  ext j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, h]

open Polynomial in
/-- The product of the distinct linear factors annihilates this operator. -/
theorem diagEnd_semisimple (d : ι → ℂ) : (diagEnd d).IsSemisimple := by
  classical
  let S := Finset.univ.image d
  let p := ∏ u ∈ S, (X - C u)
  have hp : p.Separable :=
    (separable_prod_X_sub_C_iff' (f := id) (s := S)).mpr (fun _ _ _ _ h => h)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  apply (Pi.basisFun ℂ ι).ext
  intro i
  have h : p.eval (d i) = 0 := by
    unfold p
    rw [eval_prod]
    exact Finset.prod_eq_zero (show d i ∈ S from Finset.mem_image_of_mem d (Finset.mem_univ i))
      (by simp)
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (diagEnd_basis d i), h, zero_smul]
  rfl

theorem diagEnd_det (d : ι → ℂ) : LinearMap.det (diagEnd d) = ∏ i, d i := by
  classical
  have h : LinearMap.toMatrix' (diagEnd d) = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j <;>
      simp [LinearMap.toMatrix'_apply, h]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_diagonal]

end Diagonal

section Shift

variable (m : ℕ)

/-- Right shift of coefficients in the point basis. -/
def specialShift : Module.End ℂ (Fin (m+1) → ℂ) where
  toFun v := Fin.cons (α := fun _ => ℂ) 0 (fun j => v j.castSucc)
  map_add' v w := by
    funext j
    cases j using Fin.cases <;> simp
  map_smul' a v := by
    funext j
    cases j using Fin.cases <;> simp

@[simp] theorem specialShift_zero (v : Fin (m+1) → ℂ) :
    specialShift m v 0 = 0 := by simp [specialShift]

@[simp] theorem specialShift_succ (v : Fin (m+1) → ℂ) (j : Fin m) :
    specialShift m v j.succ = v j.castSucc := by simp [specialShift]

theorem specialShift_nil : (specialShift m) ^ (m+1) = 0 := by
  have h (n : ℕ) (v : Fin (m+1) → ℂ) (j : Fin (m+1)) (hj : j.val < n) :
      ((specialShift m ^ n) v) j = 0 := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      cases j using Fin.cases with
      | zero => exact specialShift_zero _ _
      | succ j =>
        rw [specialShift_succ]
        exact ih _ (by simpa using hj)
  exact LinearMap.ext fun v => funext fun j => h (m+1) v j j.isLt

end Shift

variable (χ : ContinuousQuasiChar F) (m : ℕ)

/-- The Weil eigenvalue on the `j`th line. -/
def specialValue (g : W F) (j : Fin (m+1)) : ℂ :=
  (lift F χ g : ℂ) * (residueCard F : ℂ) ^ ((-(degree F g : ℂ)) * weight m j.val)

theorem specialValue_mul (g h : W F) (j : Fin (m+1)) :
    specialValue χ m (g*h) j = specialValue χ m g j * specialValue χ m h j := by
  unfold specialValue
  rw [degree_mul, Int.cast_add, neg_add, add_mul, Complex.cpow_add _ _ (residue_ne_zero F),
    map_mul, Units.val_mul]
  ring

theorem specialValue_succ (g : W F) (j : Fin m) :
    specialValue χ m g j.succ = modulus F g * specialValue χ m g j.castSucc := by
  unfold specialValue modulus
  rw [Fin.val_succ, Fin.val_castSucc, weight_succ, mul_add, mul_one,
    Complex.cpow_add _ _ (residue_ne_zero F), ← Int.cast_neg, Complex.cpow_intCast]
  ring

theorem specialValue_inertia (g : W F) (hg : g ∈ inertia F) (j : Fin (m+1)) :
    specialValue χ m g j = (lift F χ g : ℂ) := by
  simp [specialValue, (degree_zero_iff F g).mpr hg]

theorem specialValue_geometric (Φ : W F) (hΦ : degree F Φ = 1) (j : Fin (m+1)) :
    specialValue χ m Φ j =
      (lift F χ Φ : ℂ) * (residueCard F : ℂ) ^ (-weight m j.val) := by
  simp [specialValue, hΦ]

private def specialRep : FDRep ℂ (W F) :=
  FDRep.of (V := Fin (m+1) → ℂ)
    { toFun := fun g => diagEnd (specialValue χ m g)
      map_one' := by
        apply LinearMap.ext
        intro v
        funext j
        simp [specialValue]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        funext j
        rw [Module.End.mul_apply, diagEnd_apply, diagEnd_apply, diagEnd_apply,
          specialValue_mul, mul_assoc] }

/-- The character `χ` tensored with the special block of size `m+1`. -/
def special : Parameter F where
  rep := specialRep χ m
  sm := by
    obtain ⟨S,hS⟩ := smooth_lift F χ
    refine ⟨S, fun g hg => ?_⟩
    have hi : g ∈ inertia F := ⟨hg.1,by simp⟩
    change diagEnd (specialValue χ m g) = 1
    apply LinearMap.ext
    intro v
    funext j
    rw [diagEnd_apply, specialValue_inertia χ m g hi, hS g hg, Units.val_one, one_mul]
    rfl
  ss := by
    obtain ⟨Φ,hΦ⟩ := geometric_exists F
    exact ⟨Φ,hΦ,diagEnd_semisimple (specialValue χ m Φ)⟩
  N := specialShift m
  nil := ⟨m+1,specialShift_nil m⟩
  cov := by
    intro g v
    change diagEnd (specialValue χ m g) (specialShift m v) =
      modulus F g • specialShift m (diagEnd (specialValue χ m g) v)
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [specialValue_succ, mul_assoc]

theorem special_action (g : W F) :
    (special χ m).rep.ρ g = diagEnd (specialValue χ m g) := rfl

theorem special_apply (g : W F) (v : Fin (m+1) → ℂ) (j : Fin (m+1)) :
    ((special χ m).rep.ρ g v : Fin (m+1) → ℂ) j = specialValue χ m g j * v j := rfl

theorem special_N : (special χ m).N = specialShift m := rfl

theorem special_N_zero_iff (v : Fin (m+1) → ℂ) :
    (special χ m).N v = 0 ↔ ∀ j : Fin m, v j.castSucc = 0 := by
  change specialShift m v = 0 ↔ _
  constructor
  · intro h j
    simpa using congrFun h j.succ
  · intro h
    funext j
    cases j using Fin.cases <;> simp [h]

@[simp] theorem special_dim : (special χ m).dim = m+1 := by
  change Module.finrank ℂ (Fin (m+1) → ℂ) = m+1
  rw [Module.finrank_pi, Fintype.card_fin]

@[simp] theorem special_det : (special χ m).det = χ ^ (m+1) := by
  apply lift_injective F
  rw [← Parameter.det_spec]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (diagEnd (specialValue χ m g)) = (lift F (χ ^ (m+1)) g : ℂ)
  rw [diagEnd_det]
  unfold specialValue
  rw [Finset.prod_mul_distrib, weight_prod m _ _ (residue_ne_zero F), mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp [lift_apply]

theorem special_twist (ν : ContinuousQuasiChar F) :
    ((special χ m).twist ν).Isomorphic (special (χ * ν) m) := by
  refine ⟨LinearEquiv.refl ℂ (Fin (m+1) → ℂ), ?_, fun _ => rfl⟩
  intro g v
  change (lift F ν g : ℂ) • diagEnd (specialValue χ m g) v = diagEnd (specialValue (χ * ν) m g) v
  funext j
  rw [Pi.smul_apply, smul_eq_mul, diagEnd_apply, diagEnd_apply]
  unfold specialValue
  rw [lift_mul, MonoidHom.mul_apply, Units.val_mul]
  ring

end
end GL3LLC.Full
