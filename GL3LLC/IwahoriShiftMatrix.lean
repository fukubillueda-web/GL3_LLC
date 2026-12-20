import GL3LLC.IwahoriNormalizer

/-!
# A cyclic shift in the standard Iwahori normalizer

The shift moves one step along the lattice chain and its cube is the
scalar uniformizer. The integer shift thus separates into a scalar
power and one of three cyclic shifts, with a unique Iwahori unit left.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers

noncomputable section

variable {F : Type} [Field F] (π : Fˣ)

/-- The shift matrix for the upper Iwahori order. -/
def shift : Group3 F where
  val := !![0, 1, 0; 0, 0, 1; (π : F), 0, 0]
  inv := !![0, 0, (π : F)⁻¹; 1, 0, 0; 0, 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, π.ne_zero]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, π.ne_zero]

theorem shift_val : (shift π).val = !![0, 1, 0; 0, 0, 1; (π : F), 0, 0] := rfl

theorem shift_inv_val :
    ((shift π)⁻¹).val = !![0, 0, (π : F)⁻¹; 1, 0, 0; 0, 1, 0] := rfl

theorem shift_det : Matrix.GeneralLinearGroup.det (shift π) = π := by
  apply Units.ext
  change (shift π).val.det = (π : F)
  simp [shift_val, Matrix.det_fin_three]

theorem shift_cube : shift π ^ 3 = Units.map (algebraMap F (Mat F)).toMonoidHom π := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, shift_val, pow_succ _ 2, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]

theorem shift_diagonal (d : Fin 3 → F) :
    (shift π).val * Matrix.diagonal d * ((shift π)⁻¹).val =
      Matrix.diagonal (fun i => d (i + 1)) := by
  have h : (shift π).val * Matrix.diagonal d =
      Matrix.diagonal (fun i => d (i + 1)) * (shift π).val := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, shift_val]
    fin_cases i <;> fin_cases j <;> norm_num <;> first | rfl | exact mul_comm _ _
  rw [h, mul_assoc, Units.mul_inv, mul_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hπ : ord F (π : F) = 1)

include hπ

theorem shift_layer : HasShift F 1 (shift π) := by
  constructor
  · rw [shift_val]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [entryDepth, mem_lattice, hπ]
  · rw [shift_inv_val]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [entryDepth, mem_lattice, ord_inv, hπ]

theorem normal_form_shift (b : ℤ) (i : Fin 3) :
    HasShift F (3 * b + i.val)
      (Units.map (algebraMap F (Mat F)).toMonoidHom π ^ b * shift π ^ i.val) := by
  rw [← shift_cube]
  simpa [mul_comm] using (((shift_layer π hπ).pow 3).zpow b).mul ((shift_layer π hπ).pow i.val)

theorem normal_form (g : Group3 F) (hg : g ∈ K F) :
    ∃ (b : ℤ) (i : Fin 3) (a : Group3 F), a ∈ I F ∧
      g = (Units.map (algebraMap F (Mat F)).toMonoidHom π) ^ b * shift π ^ i.val * a := by
  obtain ⟨r, hr⟩ := (mem_K F g).mp hg
  let i : Fin 3 := ⟨(r % 3).toNat, by omega⟩
  have he : 3 * (r / 3) + (i.val : ℤ) = r := by dsimp [i]; omega
  let p := (Units.map (algebraMap F (Mat F)).toMonoidHom π) ^ (r / 3) * shift π ^ i.val
  have hp : HasShift F r p := he ▸ normal_form_shift π hπ (r / 3) i
  refine ⟨r / 3, i, p⁻¹ * g, (mem_I F _).mpr ?_, (mul_inv_cancel_left p g).symm⟩
  simpa only [neg_add_cancel] using hp.inv.mul hr

theorem normal_form_unique {b c : ℤ} {i j : Fin 3} {a d : Group3 F}
    (ha : a ∈ I F) (hd : d ∈ I F)
    (h : (Units.map (algebraMap F (Mat F)).toMonoidHom π) ^ b * shift π ^ i.val * a =
      (Units.map (algebraMap F (Mat F)).toMonoidHom π) ^ c * shift π ^ j.val * d) :
    b = c ∧ i = j ∧ a = d := by
  have h₁ := ((normal_form_shift π hπ b i).mul ((mem_I F a).mp ha)).order
  have h₂ := ((normal_form_shift π hπ c j).mul ((mem_I F d).mp hd)).order
  rw [h, h₂] at h₁
  have hbc : b = c := by omega
  have hij : i = j := by omega
  subst c j
  exact ⟨rfl, rfl, mul_left_cancel h⟩

end
end GL3LLC.IwahoriNormalizer
