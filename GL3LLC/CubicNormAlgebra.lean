import GL3LLC.Foundations
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic

open scoped BigOperators
open Polynomial
open LanglandsFirstMainLemma

namespace GL3LLC.CubicNormAlgebra

lemma esymm_one_eq_sum
    {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

lemma esymm_two_cons
    {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) :
    (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
  have hmul :
      (s.map (fun x => a * x)).sum = a * s.sum := by
    simpa using
      (Multiset.sum_map_mul_left
        (a := a) (s := s) (f := fun x : R => x))
  simp only [Multiset.esymm, Multiset.powersetCard_cons,
    Multiset.powersetCard_one, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_apply, Multiset.prod_cons,
    Multiset.prod_singleton, one_add_one_eq_two]
  rw [hmul]

/-- Newton's identity for the second elementary symmetric function. -/
theorem two_mul_esymm_two
    {R : Type*} [CommRing R] (s : Multiset R) :
    2 * s.esymm 2 =
      s.sum ^ 2 - (s.map (fun x => x ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [Multiset.esymm]
  | @cons a s ih =>
      rw [esymm_two_cons]
      simp only [Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons]
      calc
        2 * (s.esymm 2 + a * s.sum) =
            2 * s.esymm 2 + 2 * a * s.sum := by ring
        _ = (s.sum ^ 2 -
              (s.map (fun x => x ^ 2)).sum) +
              2 * a * s.sum := by rw [ih]
        _ = (a + s.sum) ^ 2 -
              (a ^ 2 + (s.map (fun x => x ^ 2)).sum) := by ring

/-- Over an algebraically closed field, the characteristic polynomial of
multiplication by an element of a finite separable extension is the product
of the linear factors indexed by all embeddings. -/
theorem map_lmul_charpoly_eq_prod_embeddings
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed E] [Infinite F]
    (x : K) :
    (Algebra.lmul F K x).charpoly.map (algebraMap F E) =
      ∏ σ : K →ₐ[F] E, (X - C (σ x)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective
    (algebraMap F E).injective).mono ?_
  rintro z ⟨a, rfl⟩
  change eval (algebraMap F E a)
      ((Algebra.lmul F K x).charpoly.map (algebraMap F E)) =
    eval (algebraMap F E a)
      (∏ σ : K →ₐ[F] E, (X - C (σ x)))
  rw [Polynomial.eval_map_apply, LinearMap.eval_charpoly]
  have hlin :
      (algebraMap F (Module.End F K) a - Algebra.lmul F K x) =
        Algebra.lmul F K (algebraMap F K a - x) := by
    ext y
    simp [Algebra.coe_lmul_eq_mul, Algebra.smul_def]
  rw [hlin, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings F E]
  change (∏ σ ∈ (Finset.univ : Finset (K →ₐ[F] E)),
      σ (algebraMap F K a - x)) =
    eval (algebraMap F E a)
      (∏ σ ∈ (Finset.univ : Finset (K →ₐ[F] E)),
        (X - C (σ x)))
  rw [Polynomial.eval_prod]
  simp

/-- For a cubic separable extension, the second signed characteristic
coefficient maps to the second elementary symmetric function of the
embedding conjugates. -/
theorem algebraMap_elementarySymmetric_two_eq_esymm_embeddings
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed E] [Infinite F]
    (hdeg : Module.finrank F K = 3)
    (x : K) :
    algebraMap F E (elementarySymmetric F K 2 x) =
      (embeddingConjugates F K E x).esymm 2 := by
  have h2 : 2 ≤ Module.finrank F K := by omega
  rw [elementarySymmetric, if_pos h2,
    map_mul, map_pow, map_neg, map_one]
  have hpoly :=
    map_lmul_charpoly_eq_prod_embeddings F K E x
  have hcoeff :=
    congrArg (fun p : E[X] =>
      p.coeff (Module.finrank F K - 2)) hpoly
  have hindex : Module.finrank F K - 2 = 1 := by omega
  rw [coeff_map, hindex] at hcoeff
  have hcoefprod :
      (∏ σ : K →ₐ[F] E, (X - C (σ x))).coeff 1 =
        (embeddingConjugates F K E x).esymm 2 := by
    have hv :=
      Multiset.prod_X_sub_C_coeff
        (embeddingConjugates F K E x) (k := 1) (by
          rw [embeddingConjugates_card F K E x, hdeg]
          omega)
    have hsign : (-1 : E) ^ 2 = 1 := by norm_num
    have hsub :
        (embeddingConjugates F K E x).card - 1 = 2 := by
      rw [embeddingConjugates_card F K E x, hdeg]
    rw [hsub, hsign, one_mul] at hv
    change
      ((embeddingConjugates F K E x).map
        (fun t => X - C t)).prod.coeff 1 =
          (embeddingConjugates F K E x).esymm 2 at hv
    have hprod :
        ((embeddingConjugates F K E x).map
          (fun t => X - C t)).prod =
            ∏ σ : K →ₐ[F] E, (X - C (σ x)) := by
      simp [embeddingConjugates, conjugate]
    rw [← hprod]
    exact hv
  rw [hindex, hcoeff, hcoefprod]
  norm_num

theorem embeddingConjugates_sq
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K]
    (x : K) :
    embeddingConjugates F K E (x ^ 2) =
      (embeddingConjugates F K E x).map
        (fun z => z ^ 2) := by
  simp [embeddingConjugates, conjugate,
    Multiset.map_map, Function.comp_def]

/-- The cubic-extension Newton identity in the base field. -/
theorem two_mul_elementarySymmetric_two
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed E] [Infinite F]
    (hdeg : Module.finrank F K = 3)
    (x : K) :
    2 * elementarySymmetric F K 2 x =
      (trace F K x) ^ 2 - trace F K (x ^ 2) := by
  apply (algebraMap F E).injective
  rw [map_sub, map_mul, map_pow]
  rw [algebraMap_elementarySymmetric_two_eq_esymm_embeddings
    F K E hdeg x]
  rw [← embeddingConjugates_sum F K E x]
  rw [← embeddingConjugates_sum F K E (x ^ 2)]
  rw [embeddingConjugates_sq F K E x]
  simpa only [map_ofNat] using
    two_mul_esymm_two (embeddingConjugates F K E x)

/-- The formula for the second elementary symmetric coefficient used in the
GL3 manuscript. -/
theorem elementarySymmetric_two_eq_trace_formula
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed E] [Infinite F]
    (hdeg : Module.finrank F K = 3)
    (h2 : (2 : F) ≠ 0)
    (x : K) :
    elementarySymmetric F K 2 x =
      ((trace F K x) ^ 2 - trace F K (x ^ 2)) / 2 := by
  have h :=
    two_mul_elementarySymmetric_two F K E hdeg x
  apply (eq_div_iff h2).2
  simpa [mul_comm] using h


/-- The elementary product identity for three conjugates. -/
theorem product_add_cross_card_three
    {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (hcard : Fintype.card I = 3)
    (x y : I → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    (∏ i, (x i + y i)) - (∏ i, x i) - (∏ i, y i) =
      (∏ i, x i) * (∑ i, y i / x i) +
        (∏ i, y i) * (∑ i, x i / y i) := by
  have hu : (Finset.univ : Finset I).card = 3 := by
    simpa using hcard
  obtain ⟨i, j, k, hij, hik, hjk, huniv⟩ :=
    Finset.card_eq_three.mp hu
  rw [huniv]
  simp [hij, hik, hjk]
  field_simp [hx i, hx j, hx k, hy i, hy j, hy k]
  ring

/-- The exact cubic norm additivity identity used to prove that the stationary
norm phase is additive on the critical quotient. -/
theorem norm_add_sub_norms
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed E]
    (hdeg : Module.finrank F K = 3)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Algebra.norm F (x + y) - Algebra.norm F x - Algebra.norm F y =
      Algebra.norm F x * trace F K (y / x) +
        Algebra.norm F y * trace F K (x / y) := by
  apply (algebraMap F E).injective
  rw [map_sub (algebraMap F E), map_sub (algebraMap F E),
    map_add (algebraMap F E), map_mul (algebraMap F E), map_mul (algebraMap F E)]
  rw [Algebra.norm_eq_prod_embeddings F E,
    Algebra.norm_eq_prod_embeddings F E,
    Algebra.norm_eq_prod_embeddings F E]
  rw [← embeddingConjugates_sum F K E (y / x),
    ← embeddingConjugates_sum F K E (x / y)]
  have hcard : Fintype.card (K →ₐ[F] E) = 3 := by
    have hc := embeddingConjugates_card F K E x
    simpa [embeddingConjugates, conjugate, hdeg] using hc
  classical
  have hcross :=
    product_add_cross_card_three hcard
      (fun σ : K →ₐ[F] E => σ x)
      (fun σ : K →ₐ[F] E => σ y)
      (fun σ => by
        intro h
        exact hx (σ.injective (by simpa using h)))
      (fun σ => by
        intro h
        exact hy (σ.injective (by simpa using h)))
  simpa [embeddingConjugates, conjugate, map_add, map_div₀] using hcross

end GL3LLC.CubicNormAlgebra
