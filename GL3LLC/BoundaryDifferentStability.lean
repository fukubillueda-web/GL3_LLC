import GL3LLC.BoundaryParameter

/-!
# Stability of the different at the boundary

Newton's second identity expresses the change in the second coefficient
through two trace products. The Iwahori bounds make that change strictly
deeper than the original coefficient. In the derivative of the new
parameter only this coefficient can then attain the minimal order.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers CubicResidueData

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (hchar : residueCharacteristic F = 3) (h : ℕ) (hm : m = 2*h)
  (hp : ¬ 3 ∣ m) (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (hdiff : A.HasDifferent h)
  (g : Group3 F) (hAD : A.SameAt D g) (j : ℕ) (hj : j < h)
  (hc : InIwahoriPower F (-(j:ℤ)) (D.embedAt g D.β - A.matrix))

include hp in
/-- Newton's second identity for an arbitrary cubic generator. -/
theorem trace_sq_second : Algebra.trace F A.E (A.β ^ 2) = A.tr ^ 2 - 2 * A.second := by
  let x := A.β + algebraMap F A.E 1
  have hgen : Algebra.adjoin F ({x} : Set A.E) = ⊤ := by
    apply top_unique
    rw [← (A.minimal hp).1]
    apply Algebra.adjoin_singleton_le
    have hx : x ∈ Algebra.adjoin F ({x} : Set A.E) := Algebra.subset_adjoin (Set.mem_singleton _)
    simpa [x] using sub_mem hx ((Algebra.adjoin F ({x} : Set A.E)).algebraMap_mem 1)
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral x) hgen
  have hd : b.dim = 3 := b.finrank.symm.trans A.degree
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  rw [hd] at hn
  change Algebra.norm F x = (-1)^3 * (minpoly F x).coeff 0 at hn
  rw [show x = A.β + algebraMap F A.E 1 from rfl, minpoly.add_algebraMap, A.minpoly_cubic hp,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, map_one, add_comm A.β,
    StationaryCubicNormExpansion.norm_one_add_cubic F A.E A.degree (by norm_num)] at hn
  simp at hn
  unfold tr
  linear_combination -2 * hn

omit [CharZero F] in
private theorem trace_at (x : D.E) : (D.embedAt g x).trace = Algebra.trace F D.E x := by
  rw [embedAt_apply, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, trace_emb]

omit [CharZero F] in
include hc in
theorem trace_difference :
    D.tr - A.tr ∈ lattice F ((-(j:ℤ)+2)/3) := by
  have ht := IwahoriTraceDual.trace_mem F hc
  rw [Matrix.trace_sub, D.trace_at g, trace_emb] at ht
  exact ht

include hchar hp hAD hc in
/-- The variation of the second coefficient has the depth of the mixed
quadratic trace term. -/
theorem second_difference :
    D.second - A.second ∈ lattice F ((-(m:ℤ)-j+2)/3) := by
  have hX := (hAD.layer (-(m : ℤ)) D.β).mpr ((mem_lattice D.E).mpr D.order.ge)
  have hY := (A.layer (-(m : ℤ)) A.β).mpr ((mem_lattice A.E).mpr A.order.ge)
  have ht := IwahoriTraceDual.trace_mem F (IwahoriUnits.add_mem F hX hY)
  rw [Matrix.trace_add, D.trace_at g, trace_emb] at ht
  have hmul := mul_mem_lattice F (A.trace_difference D g j hc) ht
  have hsq := IwahoriTraceDual.trace_mem F (StrictMatrixUniformizer.pow_sub_mem F
    (-(m:ℤ)) ((m:ℤ)-j) _ _ hX hY (by rw [show (m:ℤ)-j + -(m:ℤ) = -(j:ℤ) by omega]; exact hc) 2)
  rw [Matrix.trace_sub, ← map_pow, ← map_pow, D.trace_at g, trace_emb,
    D.trace_sq_second hp, A.trace_sq_second hp] at hsq
  let d := (-(m:ℤ)-j+2)/3
  have hd := sub_mem_lattice F (lattice_antitone F (show d ≤ _ by unfold d; omega) hmul)
    (lattice_antitone F (by unfold d; omega) hsq)
  have heq : (D.tr - A.tr) * (D.tr + A.tr) -
      ((D.tr^2 - 2*D.second) - (A.tr^2 - 2*A.second)) = 2*(D.second - A.second) := by ring
  change (D.tr - A.tr) * (D.tr + A.tr) - _ ∈ _ at hd
  rw [heq] at hd
  have ho : ord F (2:F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num) (by rw [hchar]; norm_num)
  rwa [mem_lattice, ord_mul, ho, zero_add, ← mem_lattice] at hd

include hm hp hdiff hj hc in
/-- The new trace remains above the order where its contribution to
the derivative could affect the different. -/
theorem boundary_trace_stability : D.tr ∈ lattice F ((1-(h:ℤ)+2)/3) := by
  have ht : A.tr ∈ lattice F ((-(m:ℤ) + ((h:ℤ) + 2)) / 3) := by
    change A.tr ∈ (lattice F _ : Set F)
    rw [← CubicTraceImage.trace_lattice_eq F A.E A.degree A.res A.pi A.uniformizer
      ((h:ℤ)+2) hdiff]
    exact ⟨A.β, (mem_lattice A.E).mpr A.order.ge, rfl⟩
  have hh : ¬3 ∣ h := fun hd => hp (hm.symm ▸ dvd_mul_of_dvd_right hd 2)
  have hd := A.trace_difference D g j hc
  rw [← sub_add_cancel D.tr A.tr]
  exact add_mem_lattice F (lattice_antitone F (by omega) hd) (lattice_antitone F (by omega) ht)

include hchar hm hp he hdiff hAD hj hc in
/-- A change strictly shallower than the half-depth leaves the different
and the leading digit of the second coefficient unchanged. -/
theorem boundary_different_stability :
    D.HasDifferent h ∧ D.second - A.second ∈ lattice F (1 - (h:ℤ)) ∧
      D.tr ∈ lattice F ((1-(h:ℤ)+2)/3) := by
  have hs : D.second - A.second ∈ lattice F (1-(h:ℤ)) :=
    lattice_antitone F (by omega) (A.second_difference D hchar hp g hAD j hc)
  have ht := A.boundary_trace_stability D h hm hp hdiff g j hj hc
  refine ⟨?_, hs, ht⟩
  have hsA := A.second_exact hp h hdiff hchar e he hm
  have hsD : ord F D.second = ((-(h:ℤ) : ℤ) : WithTop ℤ) := by
    have hlt : ord F A.second < ord F (D.second - A.second) := by
      rw [hsA]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) ((mem_lattice F).mp hs)
    rw [← sub_add_cancel D.second A.second, ord_add_eq_min F hlt.ne', min_eq_right hlt.le, hsA]
  have hs' : ord D.E (algebraMap F D.E D.second) = ((-3*(h:ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, ramification_three F D.E D.degree D.res, hsD,
      ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
    push_cast
    ring
  have ht' : algebraMap F D.E D.tr ∈ lattice D.E (1-(h:ℤ)) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F D.E D.degree D.res]
    have h3 := nsmul_le_nsmul_right ((mem_lattice F).mp ht) 3
    rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h3
    refine le_trans ?_ h3
    rw [WithTop.coe_le_coe]
    omega
  have h2 : (2:D.E) ∈ lattice D.E 0 := (mem_lattice_zero_iff D.E).mpr (ofNat_mem _ _)
  have hβ : D.β ∈ lattice D.E (-(m:ℤ)) := (mem_lattice D.E).mpr D.order.ge
  have hsmall := A.small_level hp h hdiff hchar e he hm.le
  have h3 : 3 * D.β ^ 2 ∈ lattice D.E (1-3*(h:ℤ)) := by
    rw [mem_lattice, D.three_beta_sq e he, WithTop.coe_le_coe]
    omega
  have hsum := sub_mem_lattice D.E h3 (lattice_antitone D.E (by omega)
    (mul_mem_lattice D.E (mul_mem_lattice D.E h2 ht') hβ))
  have hlt : ord D.E (algebraMap F D.E D.second) <
      ord D.E (3 * D.β ^ 2 - 2 * algebraMap F D.E D.tr * D.β) := by
    rw [hs']
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) ((mem_lattice D.E).mp hsum)
  obtain ⟨w, _, hw⟩ := CubicWildDifferent.exists_w F D.E D.degree D.res hchar D.pi D.uniformizer
  have hd := D.derivative_order hp w hw
  rw [ord_add_eq_min D.E hlt.ne', min_eq_right hlt.le, hs', WithTop.coe_eq_coe] at hd
  exact (show w = h by omega) ▸ (show D.HasDifferent w from hw)

end GL3LLC.CubicParameter
