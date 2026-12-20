import GL3LLC.BoundaryCompositum
import Mathlib.FieldTheory.SplittingField.Construction

/-! Centers, scales and valuation bounds for the quartic Fourier component. -/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.Quartic

open Polynomial

noncomputable section

section Algebra

variable {L : Type*} [Field L]

def phase (A J B x : L) : L := A * x ^ 4 + J * x ^ 3 + B * x ^ 2

def q (A B x : L) : L := B * x - A * x ^ 3

def IsCenter (A J B x : L) : Prop := A ^ 3 * x ^ 9 - B ^ 3 * x ^ 3 + A * x + J = 0

def centerPolynomial (A J B : L) : L[X] :=
  C (A ^ 3) * X ^ 9 - C (B ^ 3) * X ^ 3 + C A * X + C J

theorem center_aeval {T : Type*} [Field T] [Algebra L T] (A J B : L) (x : T) :
    aeval x (centerPolynomial A J B) = 0 ↔
      IsCenter (algebraMap L T A) (algebraMap L T J) (algebraMap L T B) x := by
  simp only [IsCenter, centerPolynomial, map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X]

variable [CharP L 3] {A J B x y : L}

theorem q_cube (hx : IsCenter A J B x) : q A B x ^ 3 = J + A * x := by
  rw [q, sub_pow_char, mul_pow, mul_pow, ← pow_mul]
  unfold IsCenter at hx
  linear_combination -hx

/-- Translation by any center removes the linear and cubic terms up to an
Artin–Schreier coboundary. -/
theorem centering (hx : IsCenter A J B x) (z : L) :
    phase A J B (x + z) = phase A J B x + A * z ^ 4 + B * z ^ 2 +
      (q A B x * z) ^ 3 - q A B x * z := by
  rw [mul_pow, q_cube hx, phase, phase, show (4 : ℕ) = 3 + 1 from rfl, pow_succ (x + z),
    add_pow_char _ _ 3, q]
  have h3 : (3 : L) = 0 := CharP.cast_eq_zero L 3
  linear_combination B * x * z * h3

theorem chart_phase (hx : IsCenter A J B x) {s : L} (hs : A * s ^ 4 = 1) (z : L) :
    phase A J B (x + s * z) = phase A J B x + z ^ 4 + (B * s ^ 2) * z ^ 2 +
      (q A B x * s * z) ^ 3 - q A B x * s * z := by
  rw [centering hx, mul_pow s, ← mul_assoc A, hs, one_mul, mul_pow s, ← mul_assoc B,
    ← mul_assoc (q A B x)]

theorem center_difference (hx : IsCenter A J B x) (hy : IsCenter A J B y) :
    A ^ 3 * (x - y) ^ 9 + A * (x - y) = B ^ 3 * (x - y) ^ 3 := by
  rw [show (9 : ℕ) = 3 ^ 2 by decide, sub_pow_char_pow _ _ 2 (p := 3), sub_pow_char]
  unfold IsCenter at hx hy
  linear_combination hx - hy

theorem difference_equation (hx : IsCenter A J B x) (hy : IsCenter A J B y)
    (hne : x ≠ y) : A ^ 3 * (x - y) ^ 8 - B ^ 3 * (x - y) ^ 2 + A = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination center_difference hx hy

theorem center_derivative (A J B : L) : (centerPolynomial A J B).derivative = C A := by
  have h3 : (3 : L) = 0 := CharP.cast_eq_zero L 3
  have h9 : (9 : L) = 0 := by linear_combination 3 * h3
  simp only [centerPolynomial, derivative_add, derivative_sub, derivative_C_mul,
    derivative_X_pow, derivative_X, derivative_C, Nat.cast_ofNat, h3, h9, map_zero,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero, mul_one]

theorem separable (A J B : L) (hA : A ≠ 0) : (centerPolynomial A J B).Separable := by
  rw [separable_def, center_derivative]
  refine ⟨0, C A⁻¹, ?_⟩
  rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hA, map_one]

end Algebra

section Valuation

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  (M : ℤ) (hM : 0 < M) (A J B : L)
  (hA : ord L A = ((-M : ℤ) : WithTop ℤ))
  (hJ : ord L J = ((-M : ℤ) : WithTop ℤ))
  (hB : ((-M : ℤ) : WithTop ℤ) ≤ (2 : ℕ) • ord L B)

private theorem nonzero_of_order {x : L} {r : ℤ} (h : ord L x = (r : WithTop ℤ)) :
    x ≠ 0 :=
  (ord_ne_top_iff L).mp (by rw [h]; exact WithTop.coe_ne_top)

include hA in
private theorem top_order {x : L} {r : ℤ} (hr : ord L x = (r : WithTop ℤ)) :
    ord L (A ^ 3 * x ^ 9) = ((-3 * M + 9 * r : ℤ) : WithTop ℤ) := by
  rw [ord_mul, ord_pow, ord_pow, hA, hr, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

include hB in
private theorem middle_order {x : L} {r j : ℤ} (hr : ord L x = (r : WithTop ℤ))
    (hj : 2 * j < -3 * M + 6 * r) :
    (j : WithTop ℤ) < ord L (B ^ 3 * x ^ 3) := by
  by_cases hb : B = 0
  · simp [hb]
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff L).mpr hb)
  rw [← hb, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hB
  rw [ord_mul, ord_pow, ord_pow, ← hb, hr, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, WithTop.coe_lt_coe, nsmul_eq_mul, nsmul_eq_mul]
  omega

include hM hA hJ hB in
/-- Both endpoints of the center polynomial have the same valuation at a root. -/
theorem center_order (x : L) (hx : IsCenter A J B x) :
    (9 : ℕ) • ord L x = ((2 * M : ℤ) : WithTop ℤ) := by
  have hx0 : x ≠ 0 := by
    intro h
    apply nonzero_of_order L hJ
    simpa [IsCenter, h] using hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff L).mpr hx0)
  rw [← hr, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
  by_contra he
  let j := min (-3 * M + 9 * r) (-M)
  have hb := middle_order L M B hB hr.symm (j := j) (by unfold j; omega)
  have ha : (j : WithTop ℤ) < ord L (A * x) := by
    rw [ord_mul, hA, ← hr, ← WithTop.coe_add, WithTop.coe_lt_coe]
    unfold j
    omega
  have h := (lt_min hb ha).trans_le (ord_sub L _ _)
  have ht := top_order L M A hA hr.symm
  have hn : ord L (A ^ 3 * x ^ 9) ≠ ord L J := by
    rw [ht, hJ, Ne, WithTop.coe_eq_coe]
    omega
  unfold IsCenter at hx
  rw [show B ^ 3 * x ^ 3 - A * x = A ^ 3 * x ^ 9 + J by linear_combination -hx,
    ord_add_eq_min L hn, ht, hJ, ← WithTop.coe_min] at h
  exact lt_irrefl _ h

include hA hB in
/-- Distinct centers have distance exactly the radius of the chart. -/
theorem difference_order [CharP L 3] {J : L} (x y : L)
    (hx : IsCenter A J B x) (hy : IsCenter A J B y) (hne : x ≠ y) :
    (4 : ℕ) • ord L (x - y) = (M : WithTop ℤ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff L).mpr (sub_ne_zero.mpr hne))
  rw [← hr, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul]
  by_contra he
  let j := min (-3 * M + 9 * r) (-M + r)
  have h := middle_order L M B hB hr.symm (j := j) (by unfold j; omega)
  have ht := top_order L M A hA hr.symm
  have ha : ord L (A * (x - y)) = ((-M + r : ℤ) : WithTop ℤ) := by
    rw [ord_mul, hA, ← hr, WithTop.coe_add]
  have hn : ord L (A ^ 3 * (x - y) ^ 9) ≠ ord L (A * (x - y)) := by
    rw [ht, ha, Ne, WithTop.coe_eq_coe]
    omega
  rw [← center_difference hx hy, ord_add_eq_min L hn, ht, ha, ← WithTop.coe_min] at h
  exact lt_irrefl _ h

include hA in
theorem scale_order (s : L) (hs : A * s ^ 4 = 1) :
    (4 : ℕ) • ord L s = (M : WithTop ℤ) := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff L).mpr hs0)
  have he := congrArg (ord L) hs
  rw [ord_mul, ord_pow, hA, ord_one, ← hr, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    ← WithTop.coe_zero, WithTop.coe_eq_coe] at he
  rw [← hr, ← WithTop.coe_nsmul, WithTop.coe_eq_coe]
  exact neg_add_eq_zero.mp he |>.symm

include hA hB in
/-- Translation between distinct centers has unit parameter in the chart. -/
theorem difference_scale [CharP L 3] {J : L} (x y : L)
    (hx : IsCenter A J B x) (hy : IsCenter A J B y) (hne : x ≠ y) (s : L)
    (hs : A * s ^ 4 = 1) : ord L ((x - y) / s) = 0 := by
  have hd := difference_order L M A B hA hB x y hx hy hne
  have ht := scale_order L M A hA s hs
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff L).mpr (sub_ne_zero.mpr hne))
  obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff L).mpr hs0)
  rw [← hd', ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at hd
  rw [← ht', ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ht
  rw [ord_div, ← hd', show d = t by omega, ht', ← ord_div, div_self hs0, ord_one]

include hA hB in
theorem quadratic_integral (s : L) (hs : A * s ^ 4 = 1) :
    B * s ^ 2 ∈ ringOfIntegers L := by
  rw [← ord_nonneg_iff_mem_integer, ← nsmul_nonneg_iff (by decide : (2 : ℕ) ≠ 0),
    ord_mul, ord_pow, smul_add, ← mul_smul, show (2 : ℕ) * 2 = 4 from rfl,
    scale_order L M A hA s hs]
  exact le_trans (by rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero])
    (add_le_add_left hB _)

include hM hA hJ hB in
/-- In fact the valuation is constant over the whole closed chart. -/
theorem chart_order (x s : L) (hx : IsCenter A J B x) (hs : A * s ^ 4 = 1)
    (z : L) (hz : z ∈ ringOfIntegers L) :
    (9 : ℕ) • ord L (x + s * z) = ((2 * M : ℤ) : WithTop ℤ) := by
  have hc := center_order L M hM A J B hA hJ hB x hx
  have hd := scale_order L M A hA s hs
  have hn : ord L x < ord L s := by
    by_contra! h
    have he := nsmul_le_nsmul_right (nsmul_le_nsmul_right h 4) 9
    rw [hd, smul_comm, hc, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_le_coe,
      nsmul_eq_mul, nsmul_eq_mul] at he
    omega
  have he : ord L x < ord L (s * z) := by
    rw [ord_mul]
    exact hn.trans_le (le_add_of_nonneg_right ((ord_nonneg_iff_mem_integer L z).mpr hz))
  rw [ord_add_eq_min L he.ne, min_eq_left he.le, hc]

include hM hA hJ hB in
theorem chart_bound (x s : L) (hx : IsCenter A J B x) (hs : A * s ^ 4 = 1)
    (z : L) (hz : z ∈ ringOfIntegers L) :
    ((2 * M : ℤ) : WithTop ℤ) ≤ (9 : ℕ) • ord L (x + s * z) :=
  (chart_order L M hM A J B hA hJ hB x s hx hs z hz).ge

include hM in
/-- Every term of degree at least five with the prescribed coefficient
bound has strictly positive order on the chart. -/
theorem remainder_bound (x : L) (hx : ((2 * M : ℤ) : WithTop ℤ) ≤ (9 : ℕ) • ord L x)
    (j : ℕ) (hj : 5 ≤ j) (r : L) (hr : r ∈ lattice L (-M)) :
    (M : WithTop ℤ) ≤ (9 : ℕ) • ord L (r * x ^ j) := by
  rw [ord_mul, ord_pow, smul_add, smul_comm (9 : ℕ) j]
  refine le_trans ?_ (add_le_add (nsmul_le_nsmul_right ((mem_lattice L).mp hr) 9)
    (nsmul_le_nsmul_right hx j))
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hh := nsmul_le_nsmul_left (show (0 : ℤ) ≤ 2 * M by omega) hj
  rw [nsmul_eq_mul] at hh ⊢
  omega

include hM hA hJ hB in
theorem chart_remainder (x s : L) (hx : IsCenter A J B x) (hs : A * s ^ 4 = 1)
    (z : L) (hz : z ∈ ringOfIntegers L) (j : ℕ) (hj : 5 ≤ j)
    (r : L) (hr : r ∈ lattice L (-M)) :
    0 < ord L (r * (x + s * z) ^ j) :=
  (nsmul_pos_iff (by decide : (9 : ℕ) ≠ 0)).mp <|
    (WithTop.coe_pos.mpr hM).trans_le (remainder_bound L M hM _
      (chart_bound L M hM A J B hA hJ hB x s hx hs z hz) j hj r hr)

include hM hA hJ hB in
/-- The coefficient bounds persist with the scaled order in any valued
extension, including a purely inseparable one. -/
theorem map_bounds (T : Type*) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra L T] [ValuativeExtension L T] :
    let M' := (ramificationIndex L T : ℤ) * M
    0 < M' ∧ ord T (algebraMap L T A) = ((-M' : ℤ) : WithTop ℤ) ∧
      ord T (algebraMap L T J) = ((-M' : ℤ) : WithTop ℤ) ∧
      ((-M' : ℤ) : WithTop ℤ) ≤ (2 : ℕ) • ord T (algebraMap L T B) := by
  have he : ramificationIndex L T • ((-M : ℤ) : WithTop ℤ) =
      ((-((ramificationIndex L T : ℤ) * M) : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_neg]
  dsimp only
  rw [ord_algebraMap, ord_algebraMap, ord_algebraMap, hA, hJ, he, smul_comm]
  exact ⟨mul_pos (by exact_mod_cast ramificationIndex_pos L T) hM, rfl, rfl,
    he ▸ nsmul_le_nsmul_right hB (ramificationIndex L T)⟩

end Valuation

section Existence

variable (L : Type) [Field L] [CharP L 3] (A J B : L) (hA : A ≠ 0)

include hA in
private theorem center_degree_pos : 0 < (centerPolynomial A J B).degree := by
  by_contra! hd
  have he := congrArg derivative (eq_C_of_degree_le_zero hd)
  rw [center_derivative, derivative_C, C_eq_zero] at he
  exact hA he

omit [CharP L 3] in
private theorem galois_of_splitting_product {P Q : L[X]} (hP : P.Separable)
    (hQ : Q.Separable) (T : Type) [Field T] [Algebra L T] [IsSplittingField L T (P * Q)] :
    IsGalois L T := by
  haveI := Normal.of_isSplittingField (E := T) (P * Q)
  haveI : Algebra.IsSeparable L T := by
    rw [← separableClosure.eq_top_iff]
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra]
    apply top_unique
    rw [← IsSplittingField.adjoin_rootSet T (P * Q)]
    apply Algebra.adjoin_le
    intro t ht
    change t ∈ separableClosure L T
    apply mem_separableClosure_iff.mpr
    have he := (mem_rootSet.mp ht).2
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with h | h
    · exact hP.of_dvd (minpoly.dvd _ t h)
    · exact hQ.of_dvd (minpoly.dvd _ t h)
  exact ⟨⟩

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

include hA in
/-- Once the critical point has been adjoined, a finite Galois extension
suffices for a center and for the normalized fourth root. -/
theorem exists_center_scale :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra L T) (_ : ValuativeExtension L T)
      (_ : Module.Finite L T) (_ : IsGalois L T) (_ : CharP T 3) (x s : T),
      IsCenter (algebraMap L T A) (algebraMap L T J) (algebraMap L T B) x ∧
      algebraMap L T A * s ^ 4 = 1 := by
  let P := centerPolynomial A J B
  let Q : L[X] := X ^ 4 - C A⁻¹
  let T := (P * Q).SplittingField
  haveI : Module.Finite L T := IsSplittingField.finiteDimensional T (P * Q)
  have h4 : ((4 : ℕ) : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L 3]
    decide
  have hg : IsGalois L T := galois_of_splitting_product L (P := P) (Q := Q)
    (separable A J B hA) (separable_X_pow_sub_C _ h4 (inv_ne_zero hA)) T
  have hp : 0 < P.degree := center_degree_pos L A J B hA
  have hq : 0 < Q.degree := by
    rw [show Q = X ^ 4 - C A⁻¹ from rfl, degree_X_pow_sub_C (by decide : 0 < 4)]
    decide
  have ht := IsSplittingField.splits T (P * Q)
  rw [Polynomial.map_mul] at ht
  have hn : P.map (algebraMap L T) * Q.map (algebraMap L T) ≠ 0 := by
    exact mul_ne_zero (Polynomial.map_ne_zero (by intro h; rw [h, degree_zero] at hp; simp at hp))
      (Polynomial.map_ne_zero (by intro h; rw [h, degree_zero] at hq; simp at hq))
  obtain ⟨x, hx⟩ := (ht.of_dvd hn (dvd_mul_right _ _)).exists_eval_eq_zero
    (by rw [degree_map]; exact hp.ne')
  obtain ⟨s, hs⟩ := (ht.of_dvd hn (dvd_mul_left _ _)).exists_eval_eq_zero
    (by rw [degree_map]; exact hq.ne')
  obtain ⟨v, t, l, a⟩ := BoundaryCompositum.exists_local_structure L T
  have hchar : CharP T 3 := by
    rw [← ringChar.eq L 3, Algebra.ringChar_eq L T]
    exact ringChar.charP _
  refine ⟨T, inferInstance, v, t, l, inferInstance, a, inferInstance, hg, hchar, x, s, ?_, ?_⟩
  · rw [eval_map_algebraMap] at hx
    exact (center_aeval A J B x).mp hx
  rw [eval_map_algebraMap] at hs
  change aeval s (X ^ 4 - C A⁻¹) = 0 at hs
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, map_inv₀] at hs
  rw [hs, mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap L T).injective).mpr hA)]

end Existence

end

end GL3LLC.Fourier.Quartic
