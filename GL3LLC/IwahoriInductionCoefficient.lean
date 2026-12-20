import GL3LLC.IwahoriShiftField
import GL3LLC.IwahoriDeterminantPhase
import GL3LLC.VectorIntertwining

/-!
# The coefficient of a compact induction from the Iwahori normalizer

Extend a coefficient on the inducing space by zero, then twist by a
character of the determinant. The integral over the penultimate unit
layer vanishes because an average there would lower the Swan exponent.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriInduction

open GodementJacquet IwahoriNormalizer Section17IwahoriPowers IwahoriUnits IwahoriTopology
  IwahoriCosetIntegral Section17Supercuspidal Section17ClassicalDepth VectorInduction

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type} [AddCommGroup W] [Module ℂ W]

variable (Λ : Representation ℂ (K F) W) (ν : LocalQuasiCharData F)
  (S : ℕ) (hd : 3 * (ν.conductor - 1) ≤ S)
  (hΛ : ∀ k : K F, k.val ∈ U F ((S : ℤ) + 1) (by omega) → ∀ w, Λ k w = w)

include hd in
/-- The twist is invisible on the deep subgroup. -/
theorem det_trivial (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by omega)) :
    ν.character (Matrix.GeneralLinearGroup.det u) = 1 := by
  apply ν.isConductor.trivial
  apply unitFiltration_antitone F (show ν.conductor ≤ ν.conductor - 1 + 1 by omega)
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Nat.cast_add, Nat.cast_one]
  have hx := (mem_U F _ _ u).mp hu
  have ht := IwahoriTraceDual.trace_mem F hx
  have he := IwahoriDeterminantPhase.nonlinear_error_mem F (by omega) hx
  change u.val.det - 1 ∈ _
  have h := add_mem_lattice F (lattice_antitone F
    (show ((ν.conductor - 1 : ℕ) : ℤ) + 1 ≤ (2 * ((S : ℤ) + 1) + 2) / 3 by omega) he)
    (lattice_antitone F (by omega) ht)
  rw [add_sub_cancel] at h
  convert h using 1
  abel

/-- Evaluation of an induced vector at one, followed by a functional on the
inducing space. -/
def evalOne (p : Module.Dual ℂ W) : Module.Dual ℂ (space (K F) Λ) :=
  p.comp ((LinearMap.proj 1).comp (space (K F) Λ).subtype)

abbrev indTwist := twist F (rep (K F) Λ) ν.character

variable (v : W) (p : Module.Dual ℂ W)

def matrixCoeff (g : Group3 F) : ℂ :=
  evalOne Λ p (indTwist Λ ν g (includeOne (K F) Λ v))

theorem matrixCoeff_apply (g : Group3 F) :
    matrixCoeff Λ ν v p g =
      (ν.character (Matrix.GeneralLinearGroup.det g) : ℂ) * p ((includeOne (K F) Λ v).val g) := by
  rw [matrixCoeff, indTwist, twist_apply, map_smul, smul_eq_mul]
  change _ * p ((rep (K F) Λ g (includeOne (K F) Λ v)).val 1) = _
  rw [rep_apply, one_mul]

theorem matrixCoeff_on (k : K F) :
    matrixCoeff Λ ν v p k.val =
      (ν.character (Matrix.GeneralLinearGroup.det k.val) : ℂ) * p (Λ k v) := by
  rw [matrixCoeff_apply, includeOne_apply]

theorem matrixCoeff_off (g : Group3 F) (hg : g ∉ K F) :
    matrixCoeff Λ ν v p g = 0 := by
  rw [matrixCoeff_apply]
  have h : (includeOne (K F) Λ v).val g = 0 := dif_neg hg
  rw [h, map_zero, mul_zero]

theorem matrixCoeff_one : matrixCoeff Λ ν v p 1 = p v := by
  rw [matrixCoeff_apply, includeOne_one, map_one, map_one, Units.val_one, one_mul]

include hΛ hd in
theorem fixed_vector (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by omega)) :
    indTwist Λ ν u (includeOne (K F) Λ v) = includeOne (K F) Λ v := by
  rw [indTwist, twist_apply, det_trivial ν S hd u hu, Units.val_one, one_smul]
  let k : K F := ⟨u, U_le_K F _ _ hu⟩
  exact (includeOne_comm (K F) Λ k v).symm.trans (congrArg _ (hΛ k hu v))

include hΛ hd in
theorem fixed_dual (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by omega))
    (w : space (K F) Λ) :
    evalOne Λ p (indTwist Λ ν u w) = evalOne Λ p w := by
  rw [indTwist, twist_apply, det_trivial ν S hd u hu, Units.val_one, one_smul]
  let k : K F := ⟨u, U_le_K F _ _ hu⟩
  change p ((rep (K F) Λ u w).val 1) = p (w.val 1)
  rw [rep_apply, one_mul]
  have h := w.property.1 k 1
  rw [mul_one, hΛ k hu] at h
  exact congrArg p h

include hΛ hd in
theorem matrixCoeff_isCoefficient : IsCoefficient F (indTwist Λ ν) (matrixCoeff Λ ν v p) :=
  ⟨includeOne (K F) Λ v, evalOne Λ p, fun _ => rfl, U F _ (show 0 < (S : ℤ) + 1 by omega),
    isOpen_U F _ _, fixed_dual Λ ν S hd hΛ p⟩

include hΛ hd in
theorem matrixCoeff_left (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by omega))
    (g : Group3 F) : matrixCoeff Λ ν v p (u*g) = matrixCoeff Λ ν v p g := by
  rw [matrixCoeff, map_mul, Module.End.mul_apply, fixed_dual Λ ν S hd hΛ p u hu]
  rfl

include hΛ hd in
theorem matrixCoeff_right (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by omega))
    (g : Group3 F) : matrixCoeff Λ ν v p (g*u) = matrixCoeff Λ ν v p g := by
  rw [matrixCoeff, map_mul, Module.End.mul_apply, fixed_vector Λ ν S hd hΛ v u hu]
  rfl

variable (hs : 0 < S) (hρ : IsSupercuspidal (rep (K F) Λ))
  (hsw : swanConductor F (indTwist Λ ν) = S)

include hs hd hΛ hρ hsw in
/-- A sum over a transversal for U^S/U^(S+1) vanishes. In fact, the
corresponding sum of vectors would be fixed by the entire layer U^S. -/
theorem matrixCoeff_sum_zero {ι : Type} [Fintype ι] (y : ι → Group3 F)
    (hy : ∀ i, y i ∈ U F (S : ℤ) (by omega))
    (hsep : ∀ i j, (y i)⁻¹ * y j ∈ U F ((S : ℤ) + 1) (by omega) → i = j)
    (hcover : ∀ g ∈ U F (S : ℤ) (by omega), ∃ i, (y i)⁻¹ * g ∈ U F ((S : ℤ) + 1) (by omega)) :
    ∑ i, matrixCoeff Λ ν v p (y i) = 0 := by
  let w := includeOne (K F) Λ v
  let ρ := indTwist Λ ν
  let z := ∑ i, ρ (y i) w
  have hzero : z = 0 := by
    by_contra hz
    suffices he : swanConductor F ρ ≤ S - 1 by
      change swanConductor F ρ = S at hsw
      omega
    apply swan_le_of_iwahori_fixed F ρ (supercuspidal_twist F _ hρ ν) S hs
    refine ⟨z, hz, ?_⟩
    intro x hx
    have hx' := (mem_U F (S : ℤ) (by omega) x).mpr hx
    choose d he using fun i => hcover (x * y i) ((U F _ _).mul_mem hx' (hy i))
    have hinj : Function.Injective d := by
      intro i j hij
      have hi := he i
      rw [hij] at hi
      have h := (U F _ _).mul_mem ((U F _ _).inv_mem hi) (he j)
      apply hsep
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using h
    unfold z
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.ofBijective d (Finite.injective_iff_bijective.mp hinj))
    intro i
    have h := congrArg (ρ (y (d i))) (fixed_vector Λ ν S hd hΛ v _ (he i))
    change ρ (y (d i)) (ρ _ w) = ρ (y (d i)) w at h
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
    rw [← Module.End.mul_apply, ← map_mul]
    exact h
  change ∑ i, evalOne Λ p (ρ (y i) w) = 0
  rw [← map_sum, show ∑ i, ρ (y i) w = 0 from hzero, map_zero]

variable (ψ : LocalAddCharData F)

theorem test_unit (j : ℤ) (hj : 0 < j) (u : Group3 F) (hu : u ∈ U F j hj) :
    test F ψ j 1 0 u.val = 1 := by
  rw [test, if_pos ((mem_U F j hj u).mp hu), mul_zero, Matrix.trace_zero, neg_zero]
  exact congrArg Units.val ψ.character.toAddChar.map_zero_eq_one

theorem test_support (j : ℤ) (hj : 0 < j) (u : Group3 F)
    (hu : test F ψ j 1 0 u.val ≠ 0) : u ∈ U F j hj := by
  rw [mem_U]
  exact by_contra fun h => hu (if_neg h)

variable [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
  (dg : Measure (Group3 F)) [dg.IsHaarMeasure]

include hd hΛ in
theorem deep_integral :
    let Z := fun g : Group3 F =>
      test F ψ ((S : ℤ) + 1) 1 0 g.val * matrixCoeff Λ ν v p g
    Integrable Z dg ∧
      (∫ g, Z g ∂dg) = (dg.real (U F ((S : ℤ) + 1) (by positivity) : Set (Group3 F)) : ℂ) * p v := by
  apply integral_coset F dg _ _ 1
  · intro g hg
    rw [matrixCoeff_right Λ ν S hd hΛ v p g hg, matrixCoeff_one, one_mul,
      test_unit ψ _ _ g hg, one_mul]
  · intro g hg
    rw [inv_one, one_mul]
    exact test_support ψ _ _ g (left_ne_zero_of_mul hg)

include hs hd hΛ hρ hsw in
theorem shallow_integral (t : Group3 F) (ht : HasShift F (S : ℤ) t) :
    let Z := fun g : Group3 F => test F ψ (S : ℤ) 1 0 g.val * matrixCoeff Λ ν v p g
    Integrable Z dg ∧ (∫ g, Z g ∂dg) = 0 := by
  letI := residueFieldFintype F
  have hS : 0 < (S : ℤ) := by omega
  let y := IwahoriCosets.rep F (S : ℤ) hS t.val ht.1
  have hy := IwahoriCosets.rep_mem F (S : ℤ) hS t.val ht.1
  have hsep := fun i j => (IwahoriCosets.rep_inv_mul_rep_mem_iff F (S : ℤ) hS t.val ht.1
    ht.2 t.mul_inv t.inv_mul i j).mp
  have hcover := fun g hg => (IwahoriCosets.exists_unique_rep F (S : ℤ) hS t.val ht.1
    ht.2 t.mul_inv t.inv_mul g hg).exists
  let Z := fun g : Group3 F => test F ψ (S : ℤ) 1 0 g.val * matrixCoeff Λ ν v p g
  have hval (i) (g : Group3 F) (hg : g ∈ U F ((S : ℤ) + 1) (by positivity)) :
      Z (y i * g) = matrixCoeff Λ ν v p (y i) := by
    have hm : y i * g ∈ U F (S : ℤ) hS :=
      (U F _ _).mul_mem (hy i) (U_antitone F hS _ (by omega) hg)
    unfold Z
    rw [test_unit ψ _ _ _ hm, one_mul,
      matrixCoeff_right Λ ν S hd hΛ v p g hg]
  obtain ⟨hi, he⟩ := integral_cosets F dg ((S : ℤ) + 1) (by positivity)
    y (fun i => matrixCoeff Λ ν v p (y i)) Z hsep hval
    (fun g hg => hcover g (test_support ψ _ _ g (left_ne_zero_of_mul hg)))
  rw [matrixCoeff_sum_zero Λ ν S hd hΛ v p hs hρ hsw y hy hsep hcover, mul_zero] at he
  exact ⟨hi, he⟩

end
end GL3LLC.IwahoriInduction
