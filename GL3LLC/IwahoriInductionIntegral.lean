import GL3LLC.IwahoriInductionCoefficient

/-!
# A single-shell Godement–Jacquet test on the Iwahori normalizer

Subtract a multiple of the indicator at depth S from that at depth S+1.
The volume ratio cancels precisely the Fourier terms of shift above −S.
On the primal side the extra integral vanishes by the Swan bound.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriInduction

open GodementJacquet IwahoriNormalizer Section17IwahoriPowers IwahoriUnits IwahoriTopology
  IwahoriCosetIntegral Section17Supercuspidal Section17ClassicalDepth VectorInduction

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open AutomorphicVolumePower
open scoped Classical

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

/-- The test has no Fourier contribution from layers strictly above −S. -/
def shellTest (S : ℕ) (X : Mat F) : ℂ :=
  test F ψ ((S : ℤ) + 1) 1 0 X -
    (vol F ((S : ℤ) + 1) / vol F (S : ℤ)) * test F ψ (S : ℤ) 1 0 X

include hψ in
theorem shellTest_schwartz (S : ℕ) : Schwartz F (shellTest ψ S) := by
  obtain ⟨he, E, hE, he'⟩ := test_schwartz F ψ hψ ((S : ℤ) + 1) 1 0
  obtain ⟨hd, D, hD, hd'⟩ := test_schwartz F ψ hψ (S : ℤ) 1 0
  refine ⟨he.sub ((IsLocallyConstant.const _).mul hd), E ∪ D, hE.union hD, ?_⟩
  intro X hx
  rw [shellTest, he' X (fun h => hx (Or.inl h)), hd' X (fun h => hx (Or.inr h)),
    mul_zero, sub_zero]

theorem shift_mem_iff {r : ℤ} {g : Group3 F} (hg : HasShift F r g) (j : ℤ) :
    InIwahoriPower F j g.val ↔ j ≤ r := by
  refine ⟨fun h => ?_, fun h => inIwahoriPower_antitone F h hg.1⟩
  have h' := det_mem_lattice F h
  rwa [mem_lattice, hg.det_order, WithTop.coe_le_coe] at h'

include hψ in
theorem trace_right (S : ℕ) (g : Group3 F) (hg : HasShift F (-(S : ℤ)) g)
    (u : Group3 F) (hu : u ∈ U F ((S : ℤ) + 1) (by positivity)) :
    ψ.character (g * u).val.trace = ψ.character g.val.trace := by
  have hdual : InIwahoriPower F (1 - ((S : ℤ) + 1)) g.val := by
    rw [show 1 - ((S : ℤ) + 1) = -(S : ℤ) by omega]
    exact hg.1
  have he := (IwahoriTraceDual.trace_dual F ψ hψ _ _).mpr hdual _
    ((mem_U F _ _ _).mp hu)
  rw [Matrix.trace_mul_comm] at he
  rw [Units.val_mul, show g.val * u.val = g.val + g.val * (u.val - 1) by
    rw [mul_sub, mul_one, add_sub_cancel], Matrix.trace_add,
    ContinuousAddChar.map_add_eq_mul, he, mul_one]

variable (π : Fˣ) (hπ : ord F (π : F) = 1)

section Fourier

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure] (hdμ : SelfDual F ψ μ)

include hπ hψ hdμ in
/-- The shift itself generates the auxiliary totally ramified cubic used
to count the additive digits, also in equal characteristic three. -/
theorem layer_volume (j : ℤ) : (μ.real (layer F j) : ℂ) = vol F j := by
  have hp : ¬ (3 : ℤ) ∣ 1 := by decide
  let g := shift π
  have hg := shift_layer π hπ
  let A := Algebra.adjoin F ({g.val} : Set (Mat F))
  letI : Field A := (shift_isField 1 hp g hg).toField
  obtain ⟨v,t,l,hv,hr,_,hord⟩ := shift_local 1 hp g hg
  have ho : ord A (shiftGenerator g) = 1 := by simpa using hord
  let ϖ : ringOfIntegers A :=
    ⟨shiftGenerator g, (mem_lattice_zero_iff A).mp (by rw [mem_lattice, ho]; norm_num)⟩
  have hϖ : (ValuativeRel.valuation A).IsUniformizer (ϖ : A) :=
    (ord_eq_one_iff_isUniformizer A _).mp ho
  apply IwahoriVolume.volume F A (shift_finrank 1 hp g hg) hr ϖ hϖ μ _ j
  simpa only [layer, sub_zero] using dual_volume F ψ hψ μ hdμ 0

include hψ in
private theorem test_integrable (j : ℤ) (Y : Mat F) :
    Integrable (fun X => test F ψ j 1 0 X * (ψ.character (X * Y).trace : ℂ)) μ := by
  obtain ⟨hc, D, hD, h⟩ := test_schwartz F ψ hψ j 1 0
  have ht : Continuous (fun X : Mat F => (X * Y).trace) :=
    (continuous_id.mul continuous_const).matrix_trace
  have hχ : Continuous (fun X : Mat F => (ψ.character (X * Y).trace : ℂ)) :=
    Units.continuous_val.comp (ψ.character.continuous.comp ht)
  apply (hc.continuous.mul hχ).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hD
  intro X hx
  by_contra hn
  exact hx (by rw [Pi.mul_apply, h X hn, zero_mul])

include hπ hψ hdμ in
theorem fourier_shift (S : ℕ) (r : ℤ) (g : Group3 F) (hg : HasShift F r g) :
    fourier F ψ μ (shellTest ψ S) g.val =
      if r = -(S : ℤ) then vol F ((S : ℤ) + 1) * (ψ.character g.val.trace : ℂ) else 0 := by
  let c := vol F ((S : ℤ) + 1) / vol F (S : ℤ)
  have he : fourier F ψ μ (shellTest ψ S) g.val =
      fourier F ψ μ (test F ψ ((S : ℤ) + 1) 1 0) g.val -
      c * fourier F ψ μ (test F ψ (S : ℤ) 1 0) g.val := by
    unfold GodementJacquet.fourier shellTest
    simp_rw [sub_mul, mul_assoc (vol F _ / _)]
    rw [integral_sub (test_integrable ψ hψ μ _ _)
      ((test_integrable ψ hψ μ _ _).const_mul c), integral_const_mul]
  rw [he, fourier_test F ψ hψ μ, fourier_test F ψ hψ μ, one_mul, sub_zero,
    layer_volume ψ hψ π hπ μ hdμ, layer_volume ψ hψ π hπ μ hdμ,
    shift_mem_iff hg, shift_mem_iff hg]
  by_cases h : 1 - (S : ℤ) ≤ r
  · rw [if_pos (by omega), if_pos h, if_neg (by omega), ← mul_assoc c]
    unfold c
    rw [div_mul_cancel₀ _ (vol_ne_zero F _), sub_self]
  · rw [if_neg h, mul_zero, sub_zero]
    split_ifs <;> first | rfl | omega

end Fourier

/-- A representative of the determinant shell of order −S. -/
def shifted (S : ℕ) (a : I F) : K F :=
  ⟨(shift π ^ S)⁻¹ * a.val, (K F).mul_mem
    ((K F).inv_mem ((K F).pow_mem (show shift π ∈ K F from ⟨1,shift_layer π hπ⟩) S))
    (I_le_K F a.property)⟩

@[simp] theorem shifted_val (S : ℕ) (a : I F) :
    (shifted π hπ S a).val = (shift π ^ S)⁻¹ * a.val := rfl

theorem shifted_inv_val (S : ℕ) (a : I F) :
    ((shifted π hπ S a)⁻¹).val = a.val⁻¹ * shift π ^ S := by
  rw [Subgroup.coe_inv, shifted_val, mul_inv_rev, inv_inv]

theorem shifted_det (S : ℕ) (a : I F) :
    Matrix.GeneralLinearGroup.det (shifted π hπ S a).val =
      (π ^ S)⁻¹ * Matrix.GeneralLinearGroup.det a.val := by
  rw [shifted_val, map_mul, map_inv, map_pow, shift_det]

theorem shifted_layer (S : ℕ) (a : I F) :
    HasShift F (-(S : ℤ)) (shifted π hπ S a).val := by
  simpa only [shifted_val, mul_one, add_zero] using
    ((shift_layer π hπ).pow S).inv.mul ((mem_I F a.val).mp a.property)

variable (Λ : Representation ℂ (K F) W) (ν : LocalQuasiCharData F)
  (S : ℕ) (hs : 0 < S) (hd : 3 * (ν.conductor - 1) ≤ S)
  (hΛ : ∀ k : K F, k.val ∈ U F ((S : ℤ) + 1) (by positivity) → ∀ w, Λ k w = w)
  (hρ : IsSupercuspidal (rep (K F) Λ)) (hsw : swanConductor F (indTwist Λ ν) = S)
  (v : W) (p : Module.Dual ℂ W)

def coeffTerm (a : I F) : ℂ :=
  let k := shifted π hπ S a
  (ψ.character k.val.val.trace : ℂ) * p (Λ k⁻¹ v) *
    (ν.character (Matrix.GeneralLinearGroup.det k.val) : ℂ)⁻¹

theorem coeffTerm_eq (a : I F) :
    coeffTerm ψ π hπ Λ ν S v p a =
      (ψ.character (shifted π hπ S a).val.val.trace : ℂ) *
        matrixCoeff Λ ν v p (shifted π hπ S a).val⁻¹ := by
  unfold coeffTerm
  rw [← Subgroup.coe_inv, matrixCoeff_on, Subgroup.coe_inv, map_inv, map_inv,
    Units.val_inv_eq_inv_val]
  ring

include hψ hd hΛ in
theorem coeffTerm_congr (a b : I F)
    (he : a.val⁻¹ * b.val ∈ U F ((S : ℤ) + 1) (by positivity)) :
    coeffTerm ψ π hπ Λ ν S v p a = coeffTerm ψ π hπ Λ ν S v p b := by
  have h : (shifted π hπ S b).val = (shifted π hπ S a).val * (a.val⁻¹ * b.val) := by
    rw [shifted_val, shifted_val, mul_assoc, mul_inv_cancel_left]
  rw [coeffTerm_eq, coeffTerm_eq, h, trace_right ψ hψ S _ (shifted_layer π hπ S a) _ he,
    mul_inv_rev, matrixCoeff_left Λ ν S hd hΛ v p _ ((U F _ _).inv_mem he)]

section Integrals

variable [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
  (dg : Measure (Group3 F)) [dg.IsHaarMeasure]

include hs hd hΛ hρ hsw hπ in
theorem shell_primal :
    let Z := fun g : Group3 F => shellTest ψ S g.val * matrixCoeff Λ ν v p g
    OnShell F Z 0 ∧ Integrable Z dg ∧
      (∫ g, Z g ∂dg) = (dg.real (U F ((S : ℤ) + 1) (by positivity) : Set (Group3 F)) : ℂ) * p v := by
  have hS : 0 < (S : ℤ) := by omega
  have ht : HasShift F (S : ℤ) (shift π ^ S) := by simpa using (shift_layer π hπ).pow S
  obtain ⟨hi, he⟩ := deep_integral Λ ν S hd hΛ v p hs ψ dg
  obtain ⟨hi', he'⟩ := shallow_integral Λ ν S hd hΛ v p hs hρ hsw ψ dg _ ht
  refine ⟨?_, ?_⟩
  · intro g hg
    have hm : g ∈ U F (S : ℤ) hS := by
      by_contra hn
      have hz : test F ψ (S : ℤ) 1 0 g.val = 0 :=
        by_contra fun h => hn (test_support ψ _ _ g h)
      have hz' : test F ψ ((S : ℤ) + 1) 1 0 g.val = 0 :=
        by_contra fun h => hn (U_antitone F hS (by positivity) (by omega) (test_support ψ _ _ g h))
      apply hg
      change shellTest ψ S g.val * matrixCoeff Λ ν v p g = 0
      rw [shellTest, hz', hz, mul_zero, sub_zero, zero_mul]
    simpa using ord_det_unit F (S : ℤ) hS g hm
  · let c := vol F ((S : ℤ) + 1) / vol F (S : ℤ)
    dsimp only [shellTest]
    simp_rw [sub_mul, mul_assoc (vol F _ / _)]
    refine ⟨hi.sub (hi'.const_mul c), ?_⟩
    rw [integral_sub hi (hi'.const_mul c), integral_const_mul, he, he', mul_zero, sub_zero]

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure] (hdμ : SelfDual F ψ μ)

include hψ hdμ hd hΛ in
theorem shell_dual {ι : Type} [Fintype ι] (a : ι → I F)
    (hsep : ∀ i j, (a i).val⁻¹ * (a j).val ∈ U F ((S : ℤ) + 1) (by positivity) → i = j)
    (hcover : ∀ g ∈ I F, ∃ i, (a i).val⁻¹ * g ∈ U F ((S : ℤ) + 1) (by positivity)) :
    let Z := fun g : Group3 F =>
      fourier F ψ μ (shellTest ψ S) g.val * matrixCoeff Λ ν v p g⁻¹
    OnShell F Z (S : ℤ) ∧ Integrable Z dg ∧
      (∫ g, Z g ∂dg) = (dg.real (U F ((S : ℤ) + 1) (by positivity) : Set (Group3 F)) : ℂ) *
        (vol F ((S : ℤ) + 1) * ∑ i, coeffTerm ψ π hπ Λ ν S v p (a i)) := by
  let Z := fun g : Group3 F =>
    fourier F ψ μ (shellTest ψ S) g.val * matrixCoeff Λ ν v p g⁻¹
  let J := U F ((S : ℤ) + 1) (by positivity)
  let y := fun i => (shifted π hπ S (a i)).val
  have hy (i) : HasShift F (-(S : ℤ)) (y i) := shifted_layer π hπ S (a i)
  have hsup (g : Group3 F) (hg : Z g ≠ 0) : HasShift F (-(S : ℤ)) g := by
    have hk : g⁻¹ ∈ K F := by_contra fun hn =>
      (right_ne_zero_of_mul hg) (matrixCoeff_off Λ ν v p _ hn)
    obtain ⟨r, hr⟩ := (mem_K F g).mp ((K F).inv_mem_iff.mp hk)
    have he : r = -(S : ℤ) := by
      by_contra hn
      exact hg (by unfold Z; rw [fourier_shift ψ hψ π hπ μ hdμ S r g hr, if_neg hn, zero_mul])
    rwa [← he]
  let c := fun i => vol F ((S : ℤ) + 1) * coeffTerm ψ π hπ Λ ν S v p (a i)
  have hval (i) (u : Group3 F) (hu : u ∈ J) : Z (y i * u) = c i := by
    have htu := (mem_I F u).mp (U_le_I F _ _ hu)
    have ht : HasShift F (-(S : ℤ)) (y i * u) := by
      simpa only [add_zero] using (hy i).mul htu
    unfold Z c
    rw [fourier_shift ψ hψ π hπ μ hdμ S _ _ ht, if_pos rfl,
      trace_right ψ hψ S (y i) (hy i) u hu, mul_inv_rev,
      matrixCoeff_left Λ ν S hd hΛ v p u⁻¹ (J.inv_mem hu),
      coeffTerm_eq, mul_assoc]
  have hc (g) (hg : Z g ≠ 0) : ∃ i, (y i)⁻¹ * g ∈ J := by
    have hm : shift π ^ S * g ∈ I F := by
      rw [mem_I]
      simpa only [mul_one, add_neg_cancel] using ((shift_layer π hπ).pow S).mul (hsup g hg)
    obtain ⟨i, hi⟩ := hcover _ hm
    refine ⟨i, ?_⟩
    unfold y
    rwa [shifted_val, mul_inv_rev, inv_inv, mul_assoc]
  have hs' (i j) (h : (y i)⁻¹ * y j ∈ J) : i = j := by
    apply hsep
    simpa only [y, shifted_val, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h
  obtain ⟨hint, he⟩ := integral_cosets F dg ((S : ℤ) + 1) (by positivity) y c Z hs' hval hc
  refine ⟨fun g hg => (hsup g hg).det_order, hint, ?_⟩
  rw [Finset.mul_sum]
  exact he

end Integrals

end
end GL3LLC.IwahoriInduction
