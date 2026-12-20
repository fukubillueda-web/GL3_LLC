import GL3LLC.LaurentChainRule
import GL3LLC.LaurentEmbeddingBasis
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.PowerBasis

/-!
# The different of a Laurent parameter

The derivative of the parameter and the derivative of the actual
minimal polynomial of X agree up to a unit. This includes inseparable
parameters, in which case both derivatives vanish.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

noncomputable section

variable {k : Type*} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)
  {L : Type*} [Field L] [Algebra k⸨X⸩ L] (u : k⸨X⸩ ≃+* L)
  (hu : ∀ x, algebraMap k⸨X⸩ L x = u (embed T hT x))

theorem monomial_pow (n : ℕ) :
    (single 1 1 : k⸨X⸩) ^ n = single (n : ℤ) 1 := by
  rw [RatFunc.single_zpow (n : ℤ), zpow_natCast]

/-- The target parameter generates the entire extension. -/
def powerBasis : PowerBasis k⸨X⸩ L where
  gen := u (single 1 1)
  dim := T.order.toNat
  basis := basis T hT u hu
  basis_eq_pow i := by rw [basis_apply, ← map_pow, monomial_pow]

/-- Express the first power past the basis in that basis. -/
def relationCoeffs : Fin T.order.toNat → k⸨X⸩ :=
  coords T hT (single T.order 1)

theorem relation_eq : expansion T hT (relationCoeffs T hT) = single T.order 1 :=
  expansion_coords _ _ _

include hu in
theorem minpoly_eq :
    minpoly k⸨X⸩ (u (single 1 1)) =
      Polynomial.X ^ T.order.toNat -
        ∑ i, Polynomial.C (relationCoeffs T hT i) * Polynomial.X ^ i.val := by
  let pb := powerBasis T hT u hu
  change minpoly k⸨X⸩ pb.gen = _
  rw [← pb.minpolyGen_eq, PowerBasis.minpolyGen]
  apply congrArg (fun z => Polynomial.X ^ T.order.toNat - z)
  apply Finset.sum_congr rfl
  intro i _
  change Polynomial.C ((basis T hT u hu).repr (u (single 1 1) ^ T.order.toNat) i) * _ = _
  rw [← map_pow, monomial_pow, Int.toNat_of_nonneg hT.le, basis_repr]
  rfl

private theorem relation_weight (r : ℤ) :
    (∀ i, relationCoeffs T hT i ≠ 0 → r ≤ T.order * (relationCoeffs T hT i).order + i.val) ↔
      r ≤ T.order := by
  rw [← expansion_orderTop_iff T hT, ← expansion_apply, relation_eq,
    orderTop_single one_ne_zero, WithTop.coe_le_coe]

/-- The coefficients in the relation all lie in the maximal ideal. -/
theorem relation_positive (i : Fin T.order.toNat) : AtLeast 1 (relationCoeffs T hT i) := by
  by_cases hi : relationCoeffs T hT i = 0
  · rw [hi]
    exact AtLeast.zero _
  apply (AtLeast.of_order _).weaken
  have h := (relation_weight T hT _).mpr le_rfl i hi
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hT.le
    (show (relationCoeffs T hT i).order ≤ 0 by omega)
  omega

/-- The constant coefficient has order exactly one. -/
theorem relation_constant :
    ∃ i : Fin T.order.toNat, i.val = 0 ∧ (relationCoeffs T hT i).order = 1 := by
  have h := (relation_weight T hT (T.order + 1)).not.mpr (by omega)
  push Not at h
  obtain ⟨i, hi, hw⟩ := h
  have hp : 1 ≤ (relationCoeffs T hT i).order := by
    have ht := relation_positive T hT i
    rwa [AtLeast, ← order_eq_orderTop_of_ne_zero hi, WithTop.coe_le_coe] at ht
  have hq := mul_le_mul_of_nonneg_left hp hT.le
  rw [mul_one] at hq
  refine ⟨i, by omega, ?_⟩
  by_contra hne
  have hl := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp (Ne.symm hne)) hT
  rw [mul_one] at hl
  omega

private theorem derivative_unit (x : k⸨X⸩) (hx : x.order = 1) :
    LaurentSeries.derivative k x ≠ 0 ∧ (LaurentSeries.derivative k x).order = 0 := by
  have h0 : x ≠ 0 := by
    intro h
    rw [h, order_zero] at hx
    omega
  have hn : (LaurentSeries.derivative k x).coeff 0 ≠ 0 := by
    rw [LaurentSupport.derivative_coeff, Int.cast_zero, zero_add, one_mul, zero_add,
      ← hx, Ne, coeff_order_eq_zero]
    exact h0
  have h : LaurentSeries.derivative k x ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hn
    contradiction
  refine ⟨h, le_antisymm (order_le_of_coeff_ne_zero hn) ?_⟩
  have h' := (AtLeast.of_order x).derivative
  rwa [AtLeast, hx, sub_self, ← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe] at h'

/-- The multiplier relating the two derivatives. -/
def multiplier : k⸨X⸩ :=
  expansion T hT (fun i => LaurentSeries.derivative k (relationCoeffs T hT i))

theorem multiplier_orderTop : (multiplier T hT).orderTop = 0 := by
  have h (r : ℤ) : (r : WithTop ℤ) ≤ (multiplier T hT).orderTop ↔
      ∀ i, LaurentSeries.derivative k (relationCoeffs T hT i) ≠ 0 →
        r ≤ T.order * (LaurentSeries.derivative k (relationCoeffs T hT i)).order + i.val :=
    expansion_orderTop_iff T hT _ _
  have hlo : (↑(0:ℤ) : WithTop ℤ) ≤ (multiplier T hT).orderTop := by
    apply (h _).mpr
    intro i hi
    have hd := (relation_positive T hT i).derivative
    rw [AtLeast, sub_self, ← order_eq_orderTop_of_ne_zero hi, WithTop.coe_le_coe] at hd
    exact add_nonneg (mul_nonneg hT.le hd) (Int.natCast_nonneg _)
  have hhi : ¬ (↑(1:ℤ) : WithTop ℤ) ≤ (multiplier T hT).orderTop := by
    intro h₁
    obtain ⟨i, hi, hw⟩ := relation_constant T hT
    obtain ⟨hn, ho⟩ := derivative_unit _ hw
    have he := (h _).mp h₁ i hn
    rw [ho, mul_zero, hi] at he
    omega
  have hn : multiplier T hT ≠ 0 := by intro he; simp [he] at hhi
  rw [← order_eq_orderTop_of_ne_zero hn, WithTop.coe_le_coe] at hlo hhi
  rw [← order_eq_orderTop_of_ne_zero hn, ← WithTop.coe_zero, WithTop.coe_eq_coe]
  omega

private theorem relation_diff :
    LaurentSeries.derivative k ((single 1 1 : k⸨X⸩) ^ T.order.toNat) -
      (∑ i, embed T hT (relationCoeffs T hT i) *
        LaurentSeries.derivative k (single 1 1 ^ i.val)) =
      multiplier T hT * LaurentSeries.derivative k T := by
  have h : (single 1 1 : k⸨X⸩) ^ T.order.toNat =
      ∑ i, embed T hT (relationCoeffs T hT i) * single 1 1 ^ i.val := by
    simp only [monomial_pow, Int.toNat_of_nonneg hT.le]
    exact (relation_eq T hT).symm
  rw [h, map_sum]
  simp only [LaurentSupport.derivative_mul, derivative_embed, Finset.sum_add_distrib,
    add_sub_cancel_left, multiplier, expansion_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [monomial_pow]
  ring

include hu in
/-- The minimal polynomial derivative at the target parameter equals
the derivative of T times the coefficient multiplier. -/
theorem different_eq :
    u.symm (Polynomial.aeval (u (single 1 1)) (Polynomial.derivative
      (minpoly k⸨X⸩ (u (single 1 1))))) =
      multiplier T hT * LaurentSeries.derivative k T := by
  rw [minpoly_eq T hT u hu, ← relation_diff]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_natCast, hu, RingEquiv.symm_apply_apply, derivative_X_pow]

include hu in
/-- Equality of the two orders, also when the derivatives vanish. -/
theorem different_orderTop :
    (u.symm (Polynomial.aeval (u (single 1 1)) (Polynomial.derivative
      (minpoly k⸨X⸩ (u (single 1 1)))))).orderTop =
      (LaurentSeries.derivative k T).orderTop := by
  rw [different_eq T hT u hu, orderTop_mul, multiplier_orderTop, zero_add]

theorem powerBasis_separable_iff {K M : Type*} [Field K] [Field M] [Algebra K M]
    (pb : PowerBasis K M) : Algebra.IsSeparable K M ↔
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly K pb.gen)) ≠ 0 := by
  constructor
  · intro h
    exact (Algebra.IsSeparable.isSeparable K pb.gen).aeval_derivative_ne_zero
      (minpoly.aeval K pb.gen)
  intro h
  have hs : IsSeparable K pb.gen := by
    apply (Polynomial.separable_iff_derivative_ne_zero
      (minpoly.irreducible pb.isIntegral_gen)).mpr
    intro h₀
    exact h (by rw [h₀, map_zero])
  letI := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K M).mpr hs
  refine ⟨fun x => ?_⟩
  apply IntermediateField.isSeparable_of_mem_isSeparable K M
    (L := IntermediateField.adjoin K ({pb.gen} : Set M))
  apply IntermediateField.algebra_adjoin_le_adjoin
  rw [pb.adjoin_gen_eq_top]
  exact Algebra.mem_top

include hu in
/-- The Laurent substitution extension is separable precisely when the
parameter has nonzero formal derivative. -/
theorem isSeparable_iff : Algebra.IsSeparable k⸨X⸩ L ↔ LaurentSeries.derivative k T ≠ 0 := by
  rw [powerBasis_separable_iff (powerBasis T hT u hu)]
  change Polynomial.aeval (u (single 1 1)) (Polynomial.derivative
    (minpoly k⸨X⸩ (u (single 1 1)))) ≠ 0 ↔ _
  rw [← map_ne_zero_iff u.symm u.symm.injective, Ne, ← orderTop_eq_top,
    different_orderTop T hT u hu, orderTop_eq_top]

end
end GL3LLC.LaurentEmbedding
