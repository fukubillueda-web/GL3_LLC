import GL3LLC.BoundaryInitialCharacter
import GL3LLC.BoundaryNormStability
import GL3LLC.BoundaryGeneralResidue

/-!
# Descent of the boundary correction

The choice at every depth preserves the different by the second
coefficient estimate. All the changes after the initial companion
are strictly shallower than the middle layer. Their sum is measured
in the lattice chain of the initial companion.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers CubicResidueData CubicStationaryArithmetic

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hdiff : A.HasDifferent h)
  (hs : A.IsSimple ψ)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E) (hk : A.IsCorrection ψ hψ h a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

omit [CharZero F] [CharP (ResidueField F) 3] in
theorem SameAt.add_changes {A B D : CubicParameter F m} {g t : Group3 F}
    (hAB : A.SameAt B g) {r : ℤ}
    (h₁ : InIwahoriPower F r (B.embedAt g B.β - A.matrix))
    (h₂ : InIwahoriPower F r (D.embedAt t D.β - B.matrix)) :
    InIwahoriPower F r (D.embedAt (g*t) D.β - A.matrix) := by
  have hsum := IwahoriUnits.add_mem F ((hAB.1 r _).mp h₂) h₁
  rw [mul_sub, sub_mul, ← B.embedAt_apply g B.β, sub_add_sub_cancel] at hsum
  rw [embedAt_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
  rw [embedAt_apply] at hsum
  simpa only [mul_assoc] using hsum

omit [CharZero F] [CharP (ResidueField F) 3] in
theorem SameAt.add_uniformizers {A B D : CubicParameter F m} {g t : Group3 F}
    (hAB : A.SameAt B g) {r : ℤ}
    (h₁ : InIwahoriPower F r (B.embedAt g (B.pi:B.E) - A.embed (A.pi:A.E)))
    (h₂ : InIwahoriPower F r (D.embedAt t (D.pi:D.E) - B.embed (B.pi:B.E))) :
    InIwahoriPower F r (D.embedAt (g*t) (D.pi:D.E) - A.embed (A.pi:A.E)) := by
  have hsum := IwahoriUnits.add_mem F ((hAB.1 r _).mp h₂) h₁
  rw [mul_sub, sub_mul, ← B.embedAt_apply g (B.pi:B.E), sub_add_sub_cancel] at hsum
  rw [embedAt_apply, mul_inv_rev, Units.val_mul, Units.val_mul]
  rw [embedAt_apply] at hsum
  simpa only [mul_assoc] using hsum

include hψ hψ₀ hm hp he hdiff hs ha hn hk in
set_option maxHeartbeats 1800000 in
theorem boundary_one_layer (j : ℕ) (hj : jmin m h ≤ j) (hjh : j < h)
    (ht : A.Corrected ψ k (j+1)) :
    ∃ (D : CubicParameter F m) (t : Group3 F) (k' : ContinuousQuasiChar D.E),
      A.SameAt D t ∧ InIwahoriPower F (-(j:ℤ)) (D.embedAt t D.β - A.matrix) ∧
      InIwahoriPower F ((h:ℤ)+2) (D.embedAt t (D.pi:D.E) - A.embed (A.pi:A.E)) ∧
      D.IsSimple ψ ∧ D.HasDifferent h ∧ D.Normalized a ∧
      D.IsCorrection ψ hψ h a k' ∧ D.Corrected ψ k' j := by
  have hw : m - h < 3 * jmin m h := by
    have hn' : ¬3 ∣ h := fun hd => hp (hm.symm ▸ dvd_mul_of_dvd_right hd 2)
    unfold jmin
    omega
  have hj' : 0 < j := by omega
  obtain ⟨Z,hz,hZ⟩ := A.layer_matrix ψ hψ h hdiff k hw j hj ht
  obtain ⟨B,g,hAB,hsB,_,hB⟩ := ClassicalAdjustment.vary A ψ hψ p₃ hp (A.minimal hp)
    hs h hdiff j (by omega) Z hz
  have hc : InIwahoriPower F (-(j:ℤ)) (B.embedAt g B.β - A.matrix) := by
    rwa [hB, add_sub_cancel_left]
  have hd := (A.boundary_different_stability B p₃ h hm hp e he hdiff g hAB j hjh hc).1
  have hsub : InIwahoriPower F ((m:ℤ)-j-m) (A.matrix - B.embedAt g B.β) := by
    rw [hB, sub_add_cancel_left, show (m:ℤ)-j-m = -(j:ℤ) by omega]
    exact IwahoriUnits.neg_mem F hz
  obtain ⟨D,t,hAD,hsD,hdD,hnD,hD,hu⟩ := A.normalize_change B ψ hψ p₃ hp g hAB
    a ha hn ((m:ℤ)-j) (by omega) hsub hsB h hd
  obtain ⟨k',hk'⟩ := D.exists_corrector_at ψ hψ hψ₀ hp h hdD (by omega) a ha (by omega)
  refine ⟨D,t,k',hAD,by rwa [hD],?_,hsD,hdD,hnD,hk',?_⟩
  · apply inIwahoriPower_antitone F (show (h:ℤ)+2 ≤ (m:ℤ)-j+1 by omega)
    simpa only [neg_sub] using IwahoriUnits.neg_mem F hu
  exact A.transport_corrected ψ hψ hψ₀ hp h a k hs hk (by omega) j hj' (by omega)
    (by omega) Z hz hZ D t hAD (hD.trans hB) hu k' hk'

include hψ hψ₀ hm hp he hdiff hs ha hn hk in
/-- From depth h to the first depth strictly greater than h/3. -/
theorem boundary_descent (ht : A.Corrected ψ k h) :
    ∃ (D : CubicParameter F m) (t : Group3 F) (k' : ContinuousQuasiChar D.E),
      A.SameAt D t ∧ InIwahoriPower F (1-(h:ℤ)) (D.embedAt t D.β - A.matrix) ∧
      InIwahoriPower F ((h:ℤ)+2) (D.embedAt t (D.pi:D.E) - A.embed (A.pi:A.E)) ∧
      D.IsSimple ψ ∧ D.HasDifferent h ∧ D.Normalized a ∧
      D.IsCorrection ψ hψ h a k' ∧ D.Corrected ψ k' (jmin m h) := by
  let P (j : ℕ) := ∃ (D : CubicParameter F m) (t : Group3 F) (k' : ContinuousQuasiChar D.E),
    A.SameAt D t ∧ InIwahoriPower F (1-(h:ℤ)) (D.embedAt t D.β - A.matrix) ∧
    InIwahoriPower F ((h:ℤ)+2) (D.embedAt t (D.pi:D.E) - A.embed (A.pi:A.E)) ∧
    D.IsSimple ψ ∧ D.HasDifferent h ∧ D.Normalized a ∧
    D.IsCorrection ψ hψ h a k' ∧ D.Corrected ψ k' j
  have hstart : P h := by
    refine ⟨A,1,k,?_,?_,?_,hs,hdiff,hn,hk,ht⟩
    · refine ⟨by simp, by simp, ?_⟩
      intro x hx hx'
      exact congrArg A.θ (Subtype.ext (by simp))
    · simp only [embedAt_apply, inv_one, Units.val_one, one_mul, mul_one,
        show A.embed A.β = A.matrix from rfl, sub_self]
      intro i j
      exact zero_mem _
    · simp only [embedAt_apply, inv_one, Units.val_one, one_mul, mul_one, sub_self]
      intro i j
      exact zero_mem _
  change P (jmin m h)
  refine Nat.decreasingInduction' (P := P) ?_ (by unfold jmin; omega) hstart
  intro j hjh hj v
  obtain ⟨B,g,kB,hAB,hc,hpB,hsB,hdB,hnB,hkB,hB⟩ := v
  obtain ⟨D,t,kD,hBD,hc',hpD,hrest⟩ := B.boundary_one_layer ψ hψ hψ₀ h hm hp e he hdB hsB
    a ha hnB kB hkB j hj hjh hB
  exact ⟨D,g*t,kD,hAB.trans hBD,hAB.add_changes hc
    (inIwahoriPower_antitone F (by omega) hc'),hAB.add_uniformizers hpB hpD,hrest⟩

end GL3LLC.CubicParameter
