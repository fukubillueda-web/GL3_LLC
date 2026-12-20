import GL3LLC.MixedDepressed
import GL3LLC.BoundaryNormResidues
import GL3LLC.BoundaryCorrection
import GL3LLC.BoundaryBaseUnits

/-!
# The change to a boundary parameter

The companion change has square zero. This gives the cross trace
without a second change-of-basis calculation. The endpoint parameter
need only be simple for the original character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open CubicResidueData CubicTwistResidue

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (h : ℕ) (hm : m = 2*h)
  (hp : ¬ 3 ∣ m) (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (hlt : (h:ℤ) < 3*e)
  (N s₀ s₁ : F) (heq : A.Depressed N s₀)
  (hs₀ : s₀ = 0 ∨ ord F s₀ = ((-(h:ℤ)):WithTop ℤ))
  (hs₁ : ord F s₁ = ((-(h:ℤ)):WithTop ℤ))

omit [CharZero F] in
include hm hp heq hs₀ hs₁ in
theorem boundary_matrix :
    ∃ B : Mat F, InIwahoriPower F (-(h:ℤ)) (B - A.matrix) ∧
      B^3 + algebraMap F (Mat F) s₁ * B = algebraMap F (Mat F) N ∧
      (B - A.matrix)^2 = 0 := by
  have hrel : A.β^3 + algebraMap F A.E s₀ * A.β - algebraMap F A.E 0 * A.β^2 =
      algebraMap F A.E A.N := by
    rw [map_zero, zero_mul, sub_zero, A.depressed_norm_eq hp N s₀ heq]
    exact heq
  have hs : s₀ - s₁ ∈ lattice F (-(h:ℤ)) := by
    apply sub_mem_lattice F _ ((mem_lattice F).mpr hs₁.ge)
    rcases hs₀ with rfl | ho
    · exact zero_mem _
    · exact (mem_lattice F).mpr ho.ge
  have hsd : algebraMap F A.E (s₀-s₁) ∈ lattice A.E (-(h:ℤ)-m) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
    have ht := nsmul_le_nsmul_right ((mem_lattice F).mp hs) 3
    rw [← WithTop.coe_nsmul, nsmul_eq_mul] at ht
    apply le_trans _ ht
    rw [WithTop.coe_le_coe]
    omega
  obtain ⟨B, hc, hB, hsq⟩ := A.companion_change hp s₀ 0 hrel s₁ (-(h:ℤ))
    (by rw [map_zero]; exact zero_mem _) hsd
  refine ⟨B, hc, ?_, hsq rfl⟩
  rw [← A.depressed_norm_eq hp N s₀ heq]
  exact hB

include hp heq in
theorem boundary_cross_trace (g : Group3 F) (heq' : D.Depressed N s₁)
    (hsq : (D.embedAt g D.β - A.matrix)^2 = 0) :
    (A.matrix * D.embedAt g D.β).trace = -(s₀+s₁) := by
  have hA : (A.matrix^2).trace = -2*s₀ := by
    change (A.embed A.β ^ 2).trace = _
    rw [← map_pow, trace_emb]
    exact A.depressed_trace_sq hp N s₀ heq
  have hD : (D.embedAt g D.β ^ 2).trace = -2*s₁ := by
    rw [← map_pow, embedAt_apply, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul,
      one_mul, trace_emb]
    exact D.depressed_trace_sq hp N s₁ heq'
  have ht := congrArg Matrix.trace hsq
  rw [pow_two, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_zero, ← pow_two, ← pow_two, hA, hD,
    Matrix.trace_mul_comm (D.embedAt g D.β) A.matrix] at ht
  linear_combination -ht / 2

omit [CharZero F] in
theorem SameAt.symm {A D : CubicParameter F m} {g : Group3 F} (hAD : A.SameAt D g) :
    D.SameAt A g⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · intro r X
    symm
    rw [hAD.1]
    simp [mul_assoc]
  · intro k
    rw [hAD.2.1]
    simp [mul_assoc]
  · intro k hk hk'
    rw [hAD.2.2 _ hk' ((hAD.2.1 _).mp hk')]
    exact congrArg A.θ (Subtype.ext (by simp [mul_assoc]))

include hchar hm hp in
theorem boundary_matching_uniformizer (g : Group3 F) (hAD : A.SameAt D g)
    (a : ResidueField F) (ha : a ≠ 0) (hn : D.Normalized a)
    (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix)) :
    ∃ p : ringOfIntegers A.E, (ValuativeRel.valuation A.E).IsUniformizer (p:A.E) ∧
      A.β * (p:A.E)^m = algebraMap F A.E (teichmuller F a:F) ∧
      InIwahoriPower F ((h:ℤ)+1) (D.embedAt g (D.pi:D.E) - A.embed (p:A.E)) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have eq (x : A.E) : g.val * A.embedAt g⁻¹ x * (g⁻¹).val = A.embed x := by
    simp [mul_assoc]
  have hclose : InIwahoriPower F ((h:ℤ)-m) (D.matrix - A.embedAt g⁻¹ A.β) := by
    rw [hAD.1, mul_sub, sub_mul, eq, show (h:ℤ)-m = -(h:ℤ) by omega]
    rw [embedAt_apply] at hc
    exact hc
  obtain ⟨p,hu,he',ht⟩ := D.next_uniformizer A hchar hp g⁻¹ hAD.symm a ha hn
    h (by omega) hclose
  refine ⟨p,hu,he',?_⟩
  rw [hAD.1, mul_sub, sub_mul, eq] at ht
  rw [embedAt_apply]
  exact ht

include hψ hchar hm hp he hlt heq hs₀ hs₁ in
set_option maxHeartbeats 1200000 in
/-- The new normalized cubic, and a compatible uniformizer in the old
field, in the common matrix coordinates of the original character. -/
theorem boundary_parameter (hs : A.IsSimple ψ) :
    ∃ (B : CubicParameter F m) (t : Group3 F) (a : ResidueField F),
      A.SameAt B t ∧ B.IsSimple ψ ∧ B.HasDifferent h ∧ a ≠ 0 ∧ B.Normalized a ∧
      B.Depressed N s₁ ∧ InIwahoriPower F (-(h:ℤ)) (B.embedAt t B.β - A.matrix) ∧
      (A.matrix * B.embedAt t B.β).trace = -(s₀+s₁) ∧
      ∃ p : ringOfIntegers A.E, (ValuativeRel.valuation A.E).IsUniformizer (p:A.E) ∧
        A.β * (p:A.E)^m = algebraMap F A.E (teichmuller F a:F) ∧
        InIwahoriPower F ((h:ℤ)+1) (B.embedAt t (B.pi:B.E) - A.embed (p:A.E)) := by
  obtain ⟨X, hX, hpoly, hsq⟩ := A.boundary_matrix h hm hp N s₀ s₁ heq hs₀ hs₁
  obtain ⟨w, _, hw⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res hchar A.pi A.uniformizer
  obtain ⟨D, g, hAD, hsD, _, hDX⟩ :=
    ClassicalAdjustment.vary A ψ hψ hchar hp (A.minimal hp) hs w hw h (by omega) _ hX
  rw [add_sub_cancel] at hDX
  have heD := D.depressed_of_matrix g X hDX N s₁ hpoly
  have hdD := (D.depressed_different hp hchar e he N s₁ heD (by omega)).2 h hm hs₁
  obtain ⟨B, a, k, ha, hDB, hsB, hdB, hnB, hB⟩ := D.normalization_at ψ hψ hchar hp hsD h hdD
  have hBX : B.embedAt (g*k) B.β = X := by
    rw [← hDX, embedAt_apply, embedAt_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
    rw [embedAt_apply] at hB
    change _ = g.val * D.matrix * (g⁻¹).val
    rw [← hB]
    simp only [mul_assoc]
  have hAB := hAD.trans hDB
  have heB := B.depressed_of_matrix _ _ hBX N s₁ hpoly
  rw [← hBX] at hX hsq
  exact ⟨B, g*k, a, hAB, hsB, hdB, ha, hnB, heB, hX,
    A.boundary_cross_trace B hp N s₀ s₁ heq _ heB hsq,
    A.boundary_matching_uniformizer B hchar h hm hp _ hAB a ha hnB hX⟩

end GL3LLC.CubicParameter
