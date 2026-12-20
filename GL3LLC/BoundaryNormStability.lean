import GL3LLC.BoundaryDifferentStability

/-!
# Norm and leading residue under boundary changes

The relative change of the parameter matrices is deep in the Iwahori
filtration. Its determinant controls both the scalar character value
of the norm and the residue of the second coefficient squared divided
by the norm.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (hchar : residueCharacteristic F = 3) (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (g : Group3 F) (hAD : A.SameAt D g) (j : ℕ) (hj : j < h)
  (hc : InIwahoriPower F (-(j:ℤ)) (D.embedAt g D.β - A.matrix))

include hm hj hc

/-- Relative norm congruence before passing to units. -/
theorem boundary_norm_precision :
    D.N / A.N - 1 ∈ lattice F (((m:ℤ)-j+2)/3) := by
  let X := (D.embedAt g D.β - A.matrix) * A.embed A.β⁻¹
  have hi : A.β⁻¹ ∈ lattice A.E (m:ℤ) := by
    rw [mem_lattice, ord_inv, A.beta_order, WithTop.LinearOrderedAddCommGroup.coe_neg, neg_neg]
  have hx : InIwahoriPower F ((m:ℤ)-j) X := by
    rw [show (m:ℤ)-j = -(j:ℤ)+m by omega]
    exact IwahoriTraceDual.mul_mem F hc ((A.layer _ _).mpr hi)
  have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.beta_order]; simp)
  have hdet : (1 + X).det = D.N / A.N := by
    have he : 1 + X = D.embedAt g D.β * A.embed A.β⁻¹ := by
      change 1 + (D.embedAt g D.β - A.embed A.β) * A.embed A.β⁻¹ = _
      rw [sub_mul, ← map_mul, mul_inv_cancel₀ hβ, map_one, add_sub_cancel]
    have hA : A.N ≠ 0 := (ord_ne_top_iff F).mp (by rw [A.norm_order]; simp)
    rw [he, Matrix.det_mul, D.embedAt_det g, det_emb, eq_div_iff hA, mul_assoc]
    unfold N
    rw [← map_mul, inv_mul_cancel₀ hβ, map_one, mul_one]
  have herr := IwahoriDeterminantPhase.nonlinear_error_mem F (by omega) hx
  have htr := IwahoriTraceDual.trace_mem F hx
  rw [← hdet, show (1 + X).det - 1 = ((1 + X).det - (1 + X.trace)) + X.trace by abel]
  exact add_mem_lattice F (lattice_antitone F (by omega) herr) htr

variable (n : Fˣ) (hn : (n:F) = A.N) (n' : Fˣ) (hn' : (n':F) = D.N)

include hn hn' in
theorem boundary_norm_ratio :
    n' / n ∈ unitFiltration F ((m-j+2)/3) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (m-j+2)/3 = i+1 := by
    exact ⟨(m-j+2)/3-1, by omega⟩
  rw [hi, mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val, hn', hn]
  exact lattice_antitone F (by omega) (A.boundary_norm_precision D h hm g j hj hc)

include hn hn' in
/-- Ramification multiplies the congruence depth by three, giving
triviality for any scalar restriction of the prescribed conductor bound. -/
theorem boundary_norm_scalar (B : CubicParameter F m) (ξ : ContinuousQuasiChar B.E)
    (hξ : ∀ u ∈ unitFiltration B.E (h+1), ξ u = 1) :
    ξ (Units.map (algebraMap F B.E).toMonoidHom n') =
      ξ (Units.map (algebraMap F B.E).toMonoidHom n) := by
  rw [← div_eq_one, ← map_div, ← map_div]
  apply hξ
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.coe_map, Units.val_div_eq_div_val,
    hn', hn]
  change algebraMap F B.E (D.N / A.N) - 1 ∈ lattice B.E _
  rw [← map_one (algebraMap F B.E), ← map_sub, mem_lattice, ord_algebraMap,
    ramification_three F B.E B.degree B.res]
  have h3 := nsmul_le_nsmul_right ((mem_lattice F).mp
    (A.boundary_norm_precision D h hm g j hj hc)) 3
  rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h3
  refine le_trans ?_ h3
  rw [WithTop.coe_le_coe]
  omega

include hchar hp hAD in
/-- The residue controlling the cube phase survives the change in both
the second coefficient and the norm. -/
theorem boundary_ratio_residue [CharZero F]
    (hs : ord F A.second = ((-(h:ℤ) : ℤ) : WithTop ℤ))
    (v : ringOfIntegers F) (hv : (v:F) = A.second^2 / A.N) :
    ∃ v' : ringOfIntegers F, (v':F) = D.second^2 / D.N ∧ residueMap F v' = residueMap F v := by
  have hA : A.N ≠ 0 := (ord_ne_top_iff F).mp (by rw [A.norm_order]; simp)
  have hD : D.N ≠ 0 := (ord_ne_top_iff F).mp (by rw [D.norm_order]; simp)
  have hN := A.boundary_norm_precision D h hm g j hj hc
  rw [div_sub_one hA, div_mem_lattice_iff F _ _ (-(m:ℤ)) _ A.norm_order] at hN
  have hd := A.second_difference D hchar hp g hAD j hc
  have ha : A.second ∈ lattice F (-(h:ℤ)) := (mem_lattice F).mpr hs.ge
  have hb : D.second ∈ lattice F (-(h:ℤ)) := by
    rw [← sub_add_cancel D.second A.second]
    exact add_mem_lattice F (lattice_antitone F (by omega) hd) ha
  have hsq : D.second^2 - A.second^2 ∈ lattice F (-(m:ℤ)+1) := by
    rw [sq_sub_sq, mul_comm]
    exact lattice_antitone F (by omega) (mul_mem_lattice F hd (add_mem_lattice F hb ha))
  have hprod : (v:F) * (D.N - A.N) ∈ lattice F (-(m:ℤ)+1) :=
    lattice_antitone F (by omega)
      (mul_mem_lattice F ((mem_lattice_zero_iff F).mpr v.property) hN)
  have h := sub_mem_lattice F hsq hprod
  rw [mul_sub, show (v:F) * A.N = A.second^2 by rw [hv, div_mul_cancel₀ _ hA],
    sub_sub_sub_cancel_right] at h
  have hdif := (div_mem_lattice_iff F D.N _ (-(m:ℤ)) 1 D.norm_order).mpr h
  rw [sub_div, mul_div_cancel_right₀ _ hD] at hdif
  have hv' : D.second^2 / D.N ∈ ringOfIntegers F := by
    apply (mem_lattice_zero_iff F).mp
    have ht := add_mem_lattice F (lattice_antitone F (show (0:ℤ) ≤ 1 by decide) hdif)
      ((mem_lattice_zero_iff F).mpr v.property)
    rwa [sub_add_cancel] at ht
  exact ⟨⟨_, hv'⟩, rfl, (residueMap_eq_residueMap_iff F _ _).mpr hdif⟩

end GL3LLC.CubicParameter
