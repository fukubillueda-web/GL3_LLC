import GL3LLC.BoundaryQuarticResidues

/-!
# Artin–Schreier coordinates on the other boundary roots

Given one root of the boundary quartic, its complement is an explicit
Artin–Schreier fiber. Over a finite field the absolute trace determines
whether that fiber is empty or has three elements.
-/

namespace GL3LLC.BoundaryArtinSchreier

open BoundaryConstruction BoundaryQuarticResidues ResidualCharThree CubicResidueData
open Polynomial

variable {k : Type*} [Field k] [CharP k 3] {C D y₁ : k}
  (hD : D ≠ 0) (hy₁ : y₁ ^ 4 - C * y₁ ^ 3 + D ^ 2 = 0)

include hD hy₁

private theorem transform (y : k) (hne : y ≠ y₁) :
    let z := y₁ ^ 2 / D + y₁ ^ 3 / (D * (y - y₁))
    z ^ 3 - z = -(y₁ ^ 2 / D) ↔ y ^ 4 - C * y ^ 3 + D ^ 2 = 0 := by
  let v := y - y₁
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have h₀ := root_ne_zero hD hy₁
  have he : (y₁ ^ 2 / D + y₁ ^ 3 / (D * v)) ^ 3 -
      (y₁ ^ 2 / D + y₁ ^ 3 / (D * v)) + y₁ ^ 2 / D =
      (y₁ ^ 6 / (D ^ 3 * v ^ 4)) * (y ^ 4 - C * y ^ 3 + D ^ 2) := by
    have hy : y ^ 3 = y₁ ^ 3 + v ^ 3 := by
      rw [← add_pow_char, show y₁ + v = y by dsimp [v]; ring]
    rw [add_pow_char, show y ^ 4 = y ^ 3 * y by ring, hy, show y = y₁ + v by dsimp [v]; ring]
    field_simp
    linear_combination -y₁ * (y₁ ^ 3 + v ^ 3) * hy₁
  have hcoef := div_ne_zero (pow_ne_zero 6 h₀) (mul_ne_zero (pow_ne_zero 3 hD) (pow_ne_zero 4 hv))
  dsimp only
  rw [← add_eq_zero_iff_eq_neg, he, mul_eq_zero, or_iff_right hcoef]

omit [CharP k 3] in
private theorem solution_ne {z : k} (hz : z ^ 3 - z = -(y₁ ^ 2 / D)) :
    z ≠ y₁ ^ 2 / D := by
  intro he
  have hn : z ≠ 0 := he.symm ▸ div_ne_zero (pow_ne_zero 2 (root_ne_zero hD hy₁)) hD
  rw [← he, sub_eq_neg_self] at hz
  exact pow_ne_zero 3 hn hz

omit [CharP k 3] in
private theorem coord_inverse {a b t : k} :
    a + y₁ ^ 3 / (D * (b + y₁ ^ 3 / (D * (t - a)) - b)) = t := by
  have h₀ := root_ne_zero hD hy₁
  rw [add_sub_cancel_left]
  field_simp
  ring

/-- The explicit bijection of `prop:boundary-quartic-frobenius`. -/
noncomputable def rootEquiv :
    {y : k // y ^ 4 - C * y ^ 3 + D ^ 2 = 0 ∧ y ≠ y₁} ≃
      {z : k // z ^ 3 - z = -(y₁ ^ 2 / D)} where
  toFun y := ⟨y₁ ^ 2 / D + y₁ ^ 3 / (D * (y.val - y₁)),
    (transform hD hy₁ y.val y.property.2).mpr y.property.1⟩
  invFun z := by
    have h₀ := root_ne_zero hD hy₁
    have hz := sub_ne_zero.mpr (solution_ne hD hy₁ z.property)
    let v := y₁ ^ 3 / (D * (z.val - y₁ ^ 2 / D))
    have hv : v ≠ 0 := div_ne_zero (pow_ne_zero 3 h₀) (mul_ne_zero hD hz)
    have hne : y₁ + v ≠ y₁ := by simpa using hv
    refine ⟨y₁ + v, (transform hD hy₁ _ hne).mp ?_, hne⟩
    rw [coord_inverse hD hy₁]
    exact z.property
  left_inv _ := Subtype.ext (coord_inverse hD hy₁)
  right_inv _ := Subtype.ext (coord_inverse hD hy₁)

@[simp] theorem rootEquiv_apply (y) :
    (rootEquiv hD hy₁ y).val = y₁ ^ 2 / D + y₁ ^ 3 / (D * (y.val - y₁)) := rfl

@[simp] theorem rootEquiv_symm_apply (z) :
    ((rootEquiv hD hy₁).symm z).val = y₁ + y₁ ^ 3 / (D * (z.val - y₁ ^ 2 / D)) := rfl

omit hD hy₁

variable [Fintype k]

local instance : Algebra (ZMod 3) k := ZMod.algebra k 3

omit [Fintype k] [CharP k 3] in
private theorem cube_sub_eq_zero (x : k) :
    x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [show x ^ 3 - x = x * ((x - 1) * (x + 1)) by ring,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Frobenius minus the identity has image exactly the trace-zero subspace. -/
theorem exists_solution_iff_trace (r : k) :
    (∃ z : k, z ^ 3 - z = -r) ↔ absoluteTraceThree k r = 0 := by
  let f : k →ₗ[ZMod 3] k :=
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) k).toLinearMap - LinearMap.id
  have hf (x : k) : f x = x ^ 3 - x := by
    change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) k x - x = _
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  have hker : f.ker ≤ Submodule.span (ZMod 3) ({1} : Set k) := by
    intro x hx
    rw [LinearMap.mem_ker, hf, cube_sub_eq_zero] at hx
    have h1 : (1 : k) ∈ Submodule.span (ZMod 3) ({1} : Set k) :=
      Submodule.subset_span (Set.mem_singleton _)
    rcases hx with rfl | rfl | rfl
    · exact zero_mem _
    · exact h1
    · exact neg_mem h1
  have hrange : f.range ≤ (absoluteTraceThree k).ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, hf, map_sub, absoluteTraceThree_cube, sub_self]
  have he : f.range = (absoluteTraceThree k).ker := by
    apply Submodule.eq_of_le_of_finrank_le hrange
    have hdim := Submodule.finrank_mono hker
    rw [finrank_span_singleton one_ne_zero] at hdim
    have hfr := f.finrank_range_add_finrank_ker
    have htr := (absoluteTraceThree k).finrank_range_add_finrank_ker
    have htop : (absoluteTraceThree k).range = ⊤ :=
      LinearMap.range_eq_top.mpr (Algebra.trace_surjective (ZMod 3) k)
    rw [htop, finrank_top, Module.finrank_self] at htr
    omega
  simp_rw [← hf]
  change -r ∈ f.range ↔ _
  rw [he, LinearMap.mem_ker, map_neg, neg_eq_zero]

omit [Fintype k] in
theorem standard_phase_iff_trace (r : k) :
    absoluteTraceAddCharThreeUnits k standardPsi0 r = 1 ↔ absoluteTraceThree k r = 0 := by
  rw [← Units.val_inj]
  change ZMod.stdAddChar (absoluteTraceThree k r) = (1 : ℂ) ↔ _
  rw [← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

theorem solution_card_iff_trace (r : k) :
    Nat.card {z : k // z ^ 3 - z = -r} = 3 ↔ absoluteTraceThree k r = 0 := by
  classical
  rw [← exists_solution_iff_trace]
  constructor
  · intro h
    obtain ⟨⟨⟨z, hz⟩⟩, _⟩ := Nat.card_pos_iff.mp
      (show 0 < Nat.card {z : k // z ^ 3 - z = -r} by omega)
    exact ⟨z, hz⟩
  rintro ⟨z, hz⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_three]
  have hne : (1 : k) ≠ -1 := by
    intro he
    have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
    exact one_ne_zero (by linear_combination h3 - he : (1 : k) = 0)
  refine ⟨z, z + 1, z - 1, by simp, by simp [sub_eq_add_neg], ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact fun he => hne (add_left_cancel he)
  ext x
  have he : x ^ 3 - x = -r ↔ (x - z) ^ 3 - (x - z) = 0 := by
    rw [← hz, sub_pow_char, ← sub_eq_zero]
    ring_nf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [he, cube_sub_eq_zero, sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    add_comm (1 : k), add_comm (-1 : k), sub_eq_add_neg]

include hD hy₁

/-- Given one root, the quartic splits precisely when the normalized
residue of the chosen root has zero absolute trace. -/
theorem splits_iff_trace :
    (boundaryQuartic C D).Splits ↔ absoluteTraceThree k (y₁ ^ 2 / D) = 0 := by
  classical
  have hdeg : (boundaryQuartic C D).natDegree = 4 := by
    have hlt : (Polynomial.C C * X ^ 3).natDegree < (X ^ 4 : k[X]).natDegree :=
      lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    have he : (X ^ 4 - Polynomial.C C * X ^ 3).natDegree = 4 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [boundaryQuartic, natDegree_add_eq_left_of_natDegree_lt (by rw [he]; simp), he]
  have hne : boundaryQuartic C D ≠ 0 := ne_of_apply_ne natDegree (by rw [hdeg]; simp)
  have hsep : (boundaryQuartic C D).Separable := by
    rw [Polynomial.Separable, boundaryQuartic_derivative_char_three]
    refine ⟨Polynomial.C ((D ^ 2)⁻¹), -Polynomial.C ((D ^ 2)⁻¹) * (X - Polynomial.C C), ?_⟩
    have hi : Polynomial.C ((D ^ 2)⁻¹) * Polynomial.C (D ^ 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hD), map_one]
    unfold boundaryQuartic
    linear_combination hi
  let s := (boundaryQuartic C D).roots.toFinset
  have hs (y : k) : y ∈ s ↔ y ^ 4 - C * y ^ 3 + D ^ 2 = 0 := by
    unfold s
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    simp [boundaryQuartic]
  have he : {y : k // y ^ 4 - C * y ^ 3 + D ^ 2 = 0 ∧ y ≠ y₁} ≃ ↥(s.erase y₁) :=
    Equiv.subtypeEquivRight fun y => by rw [Finset.mem_erase, hs, and_comm]
  have hc : Nat.card {z : k // z ^ 3 - z = -(y₁ ^ 2 / D)} =
      (boundaryQuartic C D).roots.card - 1 := by
    rw [← Nat.card_congr (rootEquiv hD hy₁), Nat.card_congr he, Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_erase_of_mem ((hs y₁).mpr hy₁)]
    exact congrArg (· - 1) (Multiset.toFinset_card_of_nodup (nodup_roots hsep))
  rw [splits_iff_card_roots, hdeg, ← solution_card_iff_trace, hc]
  omega

theorem splits_iff_phase :
    (boundaryQuartic C D).Splits ↔
      absoluteTraceAddCharThreeUnits k standardPsi0 (y₁ ^ 2 / D) = 1 := by
  rw [splits_iff_trace hD hy₁, standard_phase_iff_trace]

theorem splits_iff_other_root :
    (boundaryQuartic C D).Splits ↔ ∃ y : k, y ^ 4 - C * y ^ 3 + D ^ 2 = 0 ∧ y ≠ y₁ := by
  rw [splits_iff_trace hD hy₁, ← exists_solution_iff_trace]
  exact ⟨fun ⟨z, hz⟩ => ⟨_, ((rootEquiv hD hy₁).symm ⟨z, hz⟩).property⟩,
    fun ⟨y, hy⟩ => ⟨_, (rootEquiv hD hy₁ ⟨y, hy⟩).property⟩⟩

/-- In the boundary range the character value arising on a cyclic generator
detects splitting of the quartic. -/
theorem splits_iff_phase_mul (h : ℕ) (hp : ¬ 3 ∣ 2 * h) :
    (boundaryQuartic C D).Splits ↔
      absoluteTraceAddCharThreeUnits k standardPsi0 (h * (y₁ ^ 2 / D)) = 1 := by
  have hh : (h : ZMod 3) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod 3) 3]
    exact fun hd => hp (dvd_mul_of_dvd_right hd _)
  rw [splits_iff_trace hD hy₁, standard_phase_iff_trace, ← nsmul_eq_mul,
    map_nsmul, nsmul_eq_mul, mul_eq_zero, or_iff_right hh]

end GL3LLC.BoundaryArtinSchreier
