import GL3LLC.CloseIwahoriLayer
import GL3LLC.CloseRestriction
import GL3LLC.IwahoriRegular

/-!
# Transport of the last Iwahori digits and their characters

The two shift matrices use the marked uniformizers of a proximity.
An integral lift of a diagonal representative need only match the new
Teichmüller representative modulo the radical. Multiplication by the
shift power then gives the required congruence one layer deeper.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits IwahoriDigits

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)

theorem layer_shift : C.Layer 1 (shift C.leftUnit).val (shift C.rightUnit).val := by
  have h : C.Entry 1 (C.leftUnit : F) (C.rightUnit : L) := by
    have hp := Entry.zpow C 1
    rw [zpow_one,zpow_one] at hp
    exact hp
  rw [shift_val, shift_val]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [entryDepth] <;>
    first | exact Entry.zero C _ | exact Entry.one C | exact h

theorem layer_shift_pow (m : ℕ) :
    C.Layer (m:ℤ) (shift C.leftUnit ^ m).val (shift C.rightUnit ^ m).val := by
  induction m with
  | zero => simpa only [Nat.cast_zero,pow_zero,Units.val_one] using Layer.one C
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ, Units.val_mul, Units.val_mul]
    exact ih.mul C.layer_shift

variable (hn : 0 < n)

private theorem layer_diag_lift (d : Fin 3 → ResidueField F) :
    ∃ Y : Mat L, C.Layer 0 (diag F d) Y ∧
      InIwahoriPower L 1 (Y - diag L (fun i => C.residueEquiv hn (d i))) := by
  choose v hv using fun i => reduce_surjective L n (C.iso (reduce F n (teichmuller F (d i))))
  refine ⟨Matrix.diagonal (fun i => (v i : L)), ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [diag, Matrix.diagonal_apply_eq, entryDepth_zero, lt_self_iff_false, if_false]
      exact ⟨_,_,by simp,by simp,(hv i).symm⟩
    · simp only [diag, Matrix.diagonal_apply_ne _ hij]
      exact Entry.zero _ _
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, diag, Matrix.diagonal_apply_eq, entryDepth_one, le_refl, if_true]
      apply (residueMap_eq_residueMap_iff L (v i) (teichmuller L (C.residueEquiv hn (d i)))).mp
      rw [residueMap_teichmuller, ← C.residueEquiv_apply hn (hv i).symm, residueMap_teichmuller]
    · simp [diag, Matrix.diagonal_apply_ne _ hij]

variable (m : ℕ) (hm : 0 < m) (hlim : m < 3*n)
  (x : U F (m:ℤ) (by omega)) (y : U L (m:ℤ) (by omega))
  (hx : C.Layer 0 x.val.val y.val.val)

include hx hlim in
theorem digit_transport (i : Fin 3) :
    C.residueEquiv hn ((digitHom C.leftUnit C.ord_leftUnit (m:ℤ) (by omega) x).toAdd i) =
      (digitHom C.rightUnit C.ord_rightUnit (m:ℤ) (by omega) y).toAdd i := by
  let d := (digitHom C.leftUnit C.ord_leftUnit (m:ℤ) (by omega) x).toAdd
  let e := fun j => C.residueEquiv hn (d j)
  obtain ⟨Y,hY,hY'⟩ := C.layer_diag_lift hn d
  have he := (hx.sub (Layer.one C)).sub (((C.layer_shift_pow m).mul hY).weaken (by omega))
  have h₁ := (he.mem_iff (s := (m:ℤ)+1) (by omega) (by omega)).mp
    (by simpa only [zpow_natCast] using digitHom_spec C.leftUnit C.ord_leftUnit (m:ℤ) (by omega) x)
  have h₂ := IwahoriTraceDual.mul_mem L (shift_zpow_layer C.rightUnit C.ord_rightUnit (m:ℤ)).1 hY'
  rw [zpow_natCast, mul_sub] at h₂
  symm
  refine congrFun ((digitHom_eq_iff C.rightUnit C.ord_rightUnit (m:ℤ) (by omega) y e).mpr ?_) i
  rw [zpow_natCast, ← sub_add_sub_cancel (y.val.val - 1) ((shift C.rightUnit ^ m).val * Y)]
  intro i j
  rw [Matrix.add_apply]
  exact add_mem_lattice L (h₁ i j) (h₂ i j)

include hx hlim in
theorem gradedChar_transport (θ : FiniteAddChar (ResidueField F))
    (θ' : FiniteAddChar (ResidueField L)) (hθ : ∀ t, θ' (C.residueEquiv hn t) = θ t)
    (a : Coeff F) :
    gradedChar C.leftUnit C.ord_leftUnit (m:ℤ) (by omega) θ a x =
    gradedChar C.rightUnit C.ord_rightUnit (m:ℤ) (by omega) θ'
      (fun i => Units.map (C.residueEquiv hn).toMonoidHom (a i)) y := by
  apply Units.ext
  rw [gradedChar_apply, gradedChar_apply, ← hθ]
  congr 1
  simp only [dotProduct, map_sum, map_mul, C.digit_transport hn m hm hlim x y hx]
  rfl

end GL3LLC.CloseFields.Proximity
