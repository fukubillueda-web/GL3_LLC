import GL3LLC.ClassicalPerturbation

/-!
# Adaptedness under a sufficiently small perturbation

The strict inequality in the even case is important here. For an
odd level the full allowed perturbation preserves adaptedness.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic Section17IwahoriPowers
open Section17StratumConjugation IwahoriUnits

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

/-- The minimal allowed order for preservation of the even jump. -/
def adaptedDepth (m : ℕ) : ℤ := 1 - (((m+1)/2 : ℕ):ℤ)

include hψ in
theorem adapted_transfer (ha : A.IsAdapted ψ) (g : Group3 F)
    (hAD : A.SameAt D g) (hsD : D.IsSimple ψ)
    (hc : InIwahoriPower F (adaptedDepth m) (D.embedAt g D.β - A.matrix)) :
    D.IsAdapted ψ := by
  refine ⟨hsD, ?_⟩
  intro h hh hm k hk hu
  have hak := (hAD.2.1 k).mp hk
  have hau := (conj_U g hAD.1 _ _ k).mp hu
  rw [hAD.2.2 k hk hak, ha.2 h hh hm _ hak hau]
  have hk' := (mem_U F _ _ _).mp hau
  have hprod := IwahoriTraceDual.mul_mem F hc hk'
  rw [show adaptedDepth m + (h:ℤ) = 1 by unfold adaptedDepth; omega, sub_mul] at hprod
  have ht := IwahoriTraceDual.trace_mem F hprod
  rw [Matrix.trace_sub] at ht
  have hz := (ψ.trivialOnLattice_iff 1).mpr (by omega) _ ht
  have he := ContinuousAddChar.map_add_eq_mul ψ.character
    ((D.embedAt g D.β * ((g*k*g⁻¹).val - 1)).trace -
     (A.matrix * ((g*k*g⁻¹).val - 1)).trace)
    (A.matrix * ((g*k*g⁻¹).val - 1)).trace
  rw [sub_add_cancel, hz, one_mul, trace_parameter_conjugation F g k (D.embedAt g D.β)] at he
  have hcancel : (g⁻¹).val * D.embedAt g D.β * g.val = D.matrix := by
    rw [embedAt_apply]
    simp [mul_assoc, matrix, embed]
  rw [hcancel] at he
  exact he.symm

include hψ in
theorem adapted_perturb [CharZero F] (hchar : residueCharacteristic F = 3)
    (hp : ¬ 3 ∣ m) (ha : A.IsAdapted ψ) (w : ℕ) (hdiff : A.HasDifferent w)
    (B : Mat F) (hc : InIwahoriPower F (adaptedDepth m) (B - A.matrix)) :
    ∃ (D : CubicParameter F m) (g : Group3 F), A.SameAt D g ∧ D.IsAdapted ψ ∧
      D.embedAt g D.β = B := by
  have hZ : InIwahoriPower F (-((m / 2 : ℕ) : ℤ)) (B - A.matrix) :=
    inIwahoriPower_antitone F (by unfold adaptedDepth; omega) hc
  obtain ⟨D, g, hAD, hsD, _, he⟩ :=
    ClassicalAdjustment.vary A ψ hψ hchar hp (A.minimal hp) ha.1 w hdiff _ le_rfl _ hZ
  rw [add_sub_cancel] at he
  exact ⟨D, g, hAD, A.adapted_transfer D ψ hψ ha g hAD hsD (by rwa [he]), he⟩

end GL3LLC.CubicParameter
