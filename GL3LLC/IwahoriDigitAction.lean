import GL3LLC.IwahoriGraded

/-!
# Conjugation on the Iwahori digits

The cyclic shift rotates the three coordinates. A diagonal unit multiplies
each coordinate by a ratio of residues, and the first positive layer acts
trivially. These formulas determine the action of the entire normalizer.
-/

open LanglandsFirstMainLemma
open scoped Fin.CommRing

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet Section17IwahoriPowers IwahoriUnits IwahoriDigits

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem conj_U_of_mem_K {g y : Group3 F} {r : ℤ} (hg : g ∈ K F)
    (hr : 0 < r) (hy : y ∈ U F r hr) : g * y * g⁻¹ ∈ U F r hr := by
  obtain ⟨_, h⟩ := (mem_K F g).mp hg
  exact h.conj_U hr hy

variable (π : Fˣ)

private theorem shift_mul_diag (x : Fin 3 → ResidueField F) :
    (shift π).val * diag F x = diag F (fun i => x (i + 1)) * (shift π).val := by
  have h : (shift π).val * diag F x * ((shift π)⁻¹).val = diag F (fun i => x (i + 1)) :=
    shift_diagonal π _
  rw [← h, mul_assoc _ ((shift π)⁻¹).val, Units.inv_mul, mul_one]

private theorem shift_inv_mul_diag (x : Fin 3 → ResidueField F) :
    ((shift π)⁻¹).val * diag F x = diag F (fun i => x (i - 1)) * ((shift π)⁻¹).val := by
  have h := shift_mul_diag π (fun i => x (i - 1))
  simp only [add_sub_cancel_right] at h
  have h' := congrArg (fun M => ((shift π)⁻¹).val * M * ((shift π)⁻¹).val) h
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_assoc _ _ ((shift π)⁻¹).val,
    mul_assoc _ _ ((shift π)⁻¹).val, Units.mul_inv, mul_one] at h'
  exact h'.symm

theorem shift_zpow_mul_diag (s : ℤ) (x : Fin 3 → ResidueField F) :
    (shift π ^ s).val * diag F x =
      diag F (fun i => x (i + (s : Fin 3))) * (shift π ^ s).val := by
  induction s using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, mul_assoc, shift_mul_diag, ← mul_assoc, ih,
      mul_assoc, Int.cast_add, Int.cast_one]
    simp only [add_assoc]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, mul_assoc, shift_inv_mul_diag, ← mul_assoc, ih,
      mul_assoc, Int.cast_sub, Int.cast_one]
    simp only [add_sub_assoc]

variable (hπ : ord F (π : F) = 1) (r : ℤ) (hr : 0 < r)

private theorem digitHom_conj_of_mul {s : ℤ} {g : Group3 F} (hg : HasShift F s g)
    (y : U F r hr) (x : Fin 3 → ResidueField F)
    (h : g.val * (shift π ^ r).val * diag F (digitHom π hπ r hr y).toAdd =
      (shift π ^ r).val * diag F x * g.val) :
    (digitHom π hπ r hr ⟨g * y.val * g⁻¹, hg.conj_U hr y.property⟩).toAdd = x := by
  apply (digitHom_eq_iff π hπ r hr _ _).mpr
  have hc := hg.conj (digitHom_spec π hπ r hr y)
  rw [mul_sub, ← mul_assoc g.val (shift π ^ r).val, h, sub_mul,
    mul_assoc _ g.val, Units.mul_inv, mul_one, mul_sub, mul_one, sub_mul, Units.mul_inv] at hc
  exact hc

theorem digitHom_conj_shift_zpow (s : ℤ) (y : U F r hr) :
    (digitHom π hπ r hr ⟨_, (shift_zpow_layer π hπ s).conj_U hr y.property⟩).toAdd =
      fun i => (digitHom π hπ r hr y).toAdd (i + (s : Fin 3)) := by
  apply digitHom_conj_of_mul π hπ r hr (shift_zpow_layer π hπ s)
  have hc := (Commute.refl (shift π)).zpow_zpow s r
  rw [← Units.val_mul, hc.eq, Units.val_mul, mul_assoc, shift_zpow_mul_diag, mul_assoc]

theorem digitHom_conj_shift (y : U F r hr) :
    (digitHom π hπ r hr ⟨_, (shift_layer π hπ).conj_U hr y.property⟩).toAdd =
      fun i => (digitHom π hπ r hr y).toAdd (i + 1) := by
  simpa only [zpow_one, Int.cast_one] using digitHom_conj_shift_zpow π hπ r hr 1 y

private theorem diag_mul_diag (x y : Fin 3 → ResidueField F) :
    diag F x * diag F y = diag F (fun i => x i * y i) := by
  rw [diag, diag, diag, Matrix.diagonal_mul_diagonal]
  simp only [map_mul, Subring.coe_mul]

private theorem diag_mul_shift_zpow (x : Fin 3 → ResidueField F) :
    diag F x * (shift π ^ r).val =
      (shift π ^ r).val * diag F (fun i => x (i - (r : Fin 3))) := by
  rw [shift_zpow_mul_diag]
  simp only [add_sub_cancel_right]

theorem digitHom_conj_diagUnit (x : Fin 3 → (ResidueField F)ˣ) (y : U F r hr) :
    (digitHom π hπ r hr ⟨_, ((mem_I F _).mp (diagUnit_mem F x)).conj_U hr y.property⟩).toAdd =
      fun i => ((x (i - (r : Fin 3)) / x i : (ResidueField F)ˣ) : ResidueField F) *
        (digitHom π hπ r hr y).toAdd i := by
  apply digitHom_conj_of_mul π hπ r hr ((mem_I F _).mp (diagUnit_mem F x))
  rw [show (diagUnit F x).val = diag F (fun i => x i) from rfl,
    diag_mul_shift_zpow, mul_assoc, mul_assoc, diag_mul_diag, diag_mul_diag]
  congr 2
  funext i
  rw [mul_right_comm, ← Units.val_mul, div_mul_cancel]

theorem digitHom_conj_U_one {g : Group3 F} (hg : g ∈ U F 1 (by decide)) (y : U F r hr) :
    (digitHom π hπ r hr ⟨_, conj_U_of_mem_K (U_le_K F _ _ hg) hr y.property⟩).toAdd =
      (digitHom π hπ r hr y).toAdd := by
  apply (digitHom_eq_iff π hπ r hr _ _).mpr
  have hx := (mem_U F 1 (by decide) _).mp hg
  have hy := (mem_U F r hr _).mp y.property
  have hdiff : InIwahoriPower F (r + 1) (g.val * y.val.val - y.val.val * g.val) := by
    have h := IwahoriTraceDual.mul_mem F hx hy
    rw [add_comm] at h
    convert IwahoriUnits.sub_mem F h (IwahoriTraceDual.mul_mem F hy hx) using 1
    noncomm_ring
  have hg0 := ((mem_I F _).mp (U_le_I F _ _ hg)).2
  have hc := IwahoriTraceDual.mul_mem F hdiff hg0
  rw [neg_zero, add_zero, sub_mul, mul_assoc y.val.val, Units.mul_inv, mul_one] at hc
  change InIwahoriPower F (r + 1) (g.val * y.val.val * (g⁻¹).val - 1 - _)
  convert IwahoriUnits.add_mem F hc (digitHom_spec π hπ r hr y) using 1
  abel

/-- The normalizer acts by a cyclic permutation and coordinatewise
multiplication by units of the residue field. -/
theorem digitHom_conj_K (g : Group3 F) (hg : g ∈ K F) :
    ∃ (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → (ResidueField F)ˣ),
      ∀ (y : U F r hr) (i : Fin 3),
        (digitHom π hπ r hr ⟨g * y.val * g⁻¹, conj_U_of_mem_K hg hr y.property⟩).toAdd i =
          (c i : ResidueField F) * (digitHom π hπ r hr y).toAdd (σ i) := by
  obtain ⟨s, hs⟩ := (mem_K F g).mp hg
  have hp := shift_zpow_layer π hπ s
  let a := (shift π ^ s)⁻¹ * g
  have ha : a ∈ I F := (mem_I F _).mpr (by simpa only [neg_add_cancel] using hp.inv.mul hs)
  obtain ⟨x, hx⟩ := (exists_unique_diagUnit F a ha).exists
  let u := (diagUnit F x)⁻¹ * a
  have hu : u ∈ U F 1 (by decide) := hx
  have he : g = shift π ^ s * (diagUnit F x * u) := by
    simp only [u, a, mul_inv_cancel_left]
  let σ := Equiv.addRight (s : Fin 3)
  refine ⟨σ, fun i => x (σ i - (r : Fin 3)) / x (σ i), ?_⟩
  intro y i
  let z : U F r hr := ⟨_, conj_U_of_mem_K (U_le_K F _ _ hu) hr y.property⟩
  let w : U F r hr := ⟨_, ((mem_I F _).mp (diagUnit_mem F x)).conj_U hr z.property⟩
  have hy : (⟨g * y.val * g⁻¹, conj_U_of_mem_K hg hr y.property⟩ : U F r hr) =
      ⟨_, hp.conj_U hr w.property⟩ := by
    apply Subtype.ext
    change g * y.val * g⁻¹ =
      shift π ^ s * (diagUnit F x * (u * y.val * u⁻¹) * (diagUnit F x)⁻¹) * (shift π ^ s)⁻¹
    rw [he]
    simp only [mul_inv_rev, mul_assoc]
  rw [hy, digitHom_conj_shift_zpow]
  have hw := digitHom_conj_diagUnit π hπ r hr x z
  have hz := digitHom_conj_U_one π hπ r hr hu y
  rw [hz] at hw
  exact congrFun hw (σ i)

end
end GL3LLC.IwahoriNormalizer
