import GL3LLC.Foundations
import LanglandsFirstMainLemma.LocalField.MonogenicUniformizer
import LanglandsFirstMainLemma.LocalField.Valuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# The cubic different calculation

This file contains the valuation-theoretic noncancellation argument used in
Lemma `lem:cubic-different-norm` of the GL3 manuscript.

The three terms of the derivative of a cubic Eisenstein polynomial have
orders in the three distinct congruence classes 2, 1, and 0 modulo 3.
Consequently their sum has order equal to the minimum of their orders.
-/

namespace GL3LLC.CubicDifferent

open LanglandsFirstMainLemma
open Polynomial

/-- Three summands whose finite orders are respectively 2, 1, and 0 modulo
three cannot cancel at the leading term. -/
theorem three_residue_classes_order_eq_min
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (x0 x1 x2 : E) (e r s : ℤ)
    (h0 : ord E x0 = (((3 * e + 2 : ℤ)) : WithTop ℤ))
    (h1 : ord E x1 = (((3 * r + 1 : ℤ)) : WithTop ℤ))
    (h2 : ord E x2 = (((3 * s : ℤ)) : WithTop ℤ)) :
    ord E (x0 + x1 + x2) =
      min
        (min ((((3 * e + 2 : ℤ)) : WithTop ℤ))
          ((((3 * r + 1 : ℤ)) : WithTop ℤ)))
        ((((3 * s : ℤ)) : WithTop ℤ)) := by
  have h01z : (3 * e + 2 : ℤ) ≠ 3 * r + 1 := by omega
  have h01 : ord E x0 ≠ ord E x1 := by
    rw [h0, h1]
    exact_mod_cast h01z
  have hsum01 :
      ord E (x0 + x1) =
        min ((((3 * e + 2 : ℤ)) : WithTop ℤ))
          ((((3 * r + 1 : ℤ)) : WithTop ℤ)) := by
    rw [ord_add_eq_min E h01, h0, h1]
  have hmin2z : min (3 * e + 2) (3 * r + 1) ≠ 3 * s := by
    rw [min_def]
    split_ifs <;> omega
  have hsum2 : ord E (x0 + x1) ≠ ord E x2 := by
    rw [hsum01, h2, ← WithTop.coe_min]
    exact_mod_cast hmin2z
  rw [ord_add_eq_min E hsum2, hsum01, h2]

/-- In particular, the order of the sum is at most the order of its
`2 mod 3` summand.  Applied to `3*pi^2`, this is the numerical source of
the manuscript bound `w <= 3e`. -/
theorem three_residue_classes_order_le_first
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (x0 x1 x2 : E) (e r s : ℤ)
    (h0 : ord E x0 = (((3 * e + 2 : ℤ)) : WithTop ℤ))
    (h1 : ord E x1 = (((3 * r + 1 : ℤ)) : WithTop ℤ))
    (h2 : ord E x2 = (((3 * s : ℤ)) : WithTop ℤ)) :
    ord E (x0 + x1 + x2) ≤ ord E x0 := by
  rw [three_residue_classes_order_eq_min
      E x0 x1 x2 e r s h0 h1 h2, h0]
  exact le_trans (min_le_left _ _) (min_le_left _ _)

/-- A generator of the upper valuation ring over the lower valuation ring
also generates the extension field. -/
theorem field_adjoin_eq_top_of_integer_adjoin_eq_top
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E]
    (pi : ringOfIntegers E)
    (hgen : Algebra.adjoin (ringOfIntegers F)
      ({pi} : Set (ringOfIntegers E)) = ⊤) :
    Algebra.adjoin F ({(pi : E)} : Set E) = ⊤ := by
  rw [eq_top_iff]
  intro x _hx
  obtain ⟨a, b, _hb, hab⟩ :=
    IsFractionRing.div_surjective (ringOfIntegers E) x
  have hintegral (z : ringOfIntegers E) :
      (z : E) ∈ Algebra.adjoin F ({(pi : E)} : Set E) := by
    have hz : z ∈ Algebra.adjoin (ringOfIntegers F)
        ({pi} : Set (ringOfIntegers E)) := by
      rw [hgen]
      trivial
    exact Algebra.adjoin_induction (p := fun (z : ringOfIntegers E) _ =>
        (z : E) ∈ Algebra.adjoin F ({(pi : E)} : Set E))
      (fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact Algebra.subset_adjoin (Set.mem_singleton (pi : E)))
      (fun r => by
        change algebraMap F E (r : F) ∈ Algebra.adjoin F ({(pi : E)} : Set E)
        exact (Algebra.adjoin F ({(pi : E)} : Set E)).algebraMap_mem (r : F))
      (fun u v _ _ hu hv => by
        simpa only [Subring.coe_add] using
          (Algebra.adjoin F ({(pi : E)} : Set E)).add_mem hu hv)
      (fun u v _ _ hu hv => by
        simpa only [Subring.coe_mul] using
          (Algebra.adjoin F ({(pi : E)} : Set E)).mul_mem hu hv)
      hz
  have ha : algebraMap (ringOfIntegers E) E a ∈
      Algebra.adjoin F ({(pi : E)} : Set E) := by
    rw [congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) a]
    exact hintegral a
  have hb : algebraMap (ringOfIntegers E) E b ∈
      Algebra.adjoin F ({(pi : E)} : Set E) := by
    rw [congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) b]
    exact hintegral b
  have hbInv : (algebraMap (ringOfIntegers E) E b)⁻¹ ∈
      Algebra.adjoin F ({(pi : E)} : Set E) :=
    (Algebra.IsIntegral.isIntegral
      (algebraMap (ringOfIntegers E) E b)).inv_mem hb
  rw [← hab]
  simpa only [div_eq_mul_inv] using
    (Algebra.adjoin F ({(pi : E)} : Set E)).mul_mem ha hbInv

/-- For a monogenic finite separable extension of local fields, the different
ideal is generated by the derivative of the integral minimal polynomial. -/
theorem differentIdeal_eq_span_derivative_of_monogenic
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (pi : ringOfIntegers E)
    (hgen : Algebra.adjoin (ringOfIntegers F)
      ({pi} : Set (ringOfIntegers E)) = ⊤) :
    differentIdeal (ringOfIntegers F) (ringOfIntegers E) =
      Ideal.span {Polynomial.aeval pi
        (Polynomial.derivative
          (minpoly (ringOfIntegers F) pi))} := by
  have hfield :
      Algebra.adjoin F ({(pi : E)} : Set E) = ⊤ :=
    field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi hgen
  letI : IsIntegralClosure (ringOfIntegers E)
      (ringOfIntegers F) E :=
    ringOfIntegers_isIntegralClosure F E
  have h := conductor_mul_differentIdeal
    (ringOfIntegers F) F E pi hfield
  have hcond :
      conductor (ringOfIntegers F) pi = ⊤ :=
    conductor_eq_top_of_adjoin_eq_top hgen
  rw [hcond] at h
  simpa using h

/-- The derivative of a monic cubic is the expected three-term expression. -/
theorem derivative_eval_monic_cubic
    {K : Type*} [Field K] (p : K[X]) (hp : p.Monic)
    (hdeg : p.natDegree = 3) (x : K) :
    p.derivative.eval x =
      (3 : K) * x ^ 2 + (2 : K) * p.coeff 2 * x + p.coeff 1 := by
  rw [Polynomial.derivative_eval]
  rw [Polynomial.sum_over_range p (by intro n; simp)]
  rw [hdeg]
  have hlead : p.coeff 3 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact hp
  norm_num [Finset.sum_range_succ, hlead]
  ring

/-- The noncancellation statement with the zero-coefficient cases included.
This is the form needed for a cubic minimal polynomial, where one or both
intermediate coefficients may vanish. -/
theorem three_residue_classes_order_eq_min_of_zero_or
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (x0 x1 x2 : E) (e : ℤ)
    (h0 : ord E x0 = (((3 * e + 2 : ℤ)) : WithTop ℤ))
    (h1 : x1 = 0 ∨ ∃ r : ℤ,
      ord E x1 = (((3 * r + 1 : ℤ)) : WithTop ℤ))
    (h2 : x2 = 0 ∨ ∃ s : ℤ,
      ord E x2 = (((3 * s : ℤ)) : WithTop ℤ)) :
    ord E (x0 + x1 + x2) =
      min (min (ord E x0) (ord E x1)) (ord E x2) := by
  rcases h1 with hx1 | ⟨r, hr⟩
  · subst x1
    rcases h2 with hx2 | ⟨s, hs⟩
    · subst x2
      simp [h0]
    · have h02z : (3 * e + 2 : ℤ) ≠ 3 * s := by omega
      have h02 : ord E x0 ≠ ord E x2 := by
        rw [h0, hs]
        exact_mod_cast h02z
      simpa using (ord_add_eq_min E h02)
  · rcases h2 with hx2 | ⟨s, hs⟩
    · subst x2
      have h01z : (3 * e + 2 : ℤ) ≠ 3 * r + 1 := by omega
      have h01 : ord E x0 ≠ ord E x1 := by
        rw [h0, hr]
        exact_mod_cast h01z
      simpa using (ord_add_eq_min E h01)
    · have h01z : (3 * e + 2 : ℤ) ≠ 3 * r + 1 := by omega
      have h01 : ord E x0 ≠ ord E x1 := by
        rw [h0, hr]
        exact_mod_cast h01z
      have hsum01 :
          ord E (x0 + x1) =
            min ((((3 * e + 2 : ℤ)) : WithTop ℤ))
              ((((3 * r + 1 : ℤ)) : WithTop ℤ)) := by
        rw [ord_add_eq_min E h01, h0, hr]
      have hmin2z : min (3 * e + 2) (3 * r + 1) ≠ 3 * s := by
        rw [min_def]
        split_ifs <;> omega
      have hsum2 : ord E (x0 + x1) ≠ ord E x2 := by
        rw [hsum01, hs, ← WithTop.coe_min]
        exact_mod_cast hmin2z
      rw [ord_add_eq_min E hsum2, hsum01, h0, hr, hs]

/-- If an element generates a cubic field extension, its minimal polynomial
has degree three. -/
theorem minpoly_natDegree_eq_three
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    (x : E) (hx : Algebra.adjoin F ({x} : Set E) = ⊤)
    (hdegree : Module.finrank F E = 3) :
    (minpoly F x).natDegree = 3 := by
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let pb := PowerBasis.ofAdjoinEqTop hint hx
  calc
    (minpoly F x).natDegree = pb.dim := by
      symm
      exact PowerBasis.ofAdjoinEqTop_dim hint hx
    _ = Module.finrank F E := (PowerBasis.finrank pb).symm
    _ = 3 := hdegree

/-- Evaluation of a monic cubic, used with the minimal-polynomial relation
to identify the norm quotient. -/
theorem eval_monic_cubic
    {K : Type*} [Field K] (p : K[X]) (hp : p.Monic)
    (hdeg : p.natDegree = 3) (x : K) :
    p.eval x =
      x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range]
  rw [hdeg]
  have hlead : p.coeff 3 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact hp
  norm_num [Finset.sum_range_succ, hlead]
  ring

/-- For a cubic generator, the norm quotient is exactly the expression used
in the proof of `lem:cubic-different-norm`:
`N(pi)/pi^3 = 1 + a₂/pi + a₁/pi²`. -/
theorem cubic_norm_quotient_identity
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Module.Free F E] [Module.Finite F E]
    (x : E) (hxgen : Algebra.adjoin F ({x} : Set E) = ⊤)
    (hdegree : Module.finrank F E = 3) (hx0 : x ≠ 0) :
    algebraMap F E (Algebra.norm F x) / x ^ 3 =
      1 + algebraMap F E ((minpoly F x).coeff 2) / x +
        algebraMap F E ((minpoly F x).coeff 1) / x ^ 2 := by
  have hxint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let pb := PowerBasis.ofAdjoinEqTop hxint hxgen
  have hdim : pb.dim = 3 := by
    calc
      pb.dim = Module.finrank F E := (PowerBasis.finrank pb).symm
      _ = 3 := hdegree
  have hdeg : (minpoly F x).natDegree = 3 := by
    calc
      (minpoly F x).natDegree = pb.dim := by
        symm
        exact PowerBasis.ofAdjoinEqTop_dim hxint hxgen
      _ = 3 := hdim
  have hnorm0 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hnorm :
      Algebra.norm F x = -(minpoly F x).coeff 0 := by
    change Algebra.norm F x =
      (-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 at hnorm0
    rw [hdeg] at hnorm0
    norm_num at hnorm0 ⊢
    exact hnorm0
  let q : E[X] := (minpoly F x).map (algebraMap F E)
  have hqmonic : q.Monic := (minpoly.monic hxint).map _
  have hqdeg : q.natDegree = 3 := by
    dsimp [q]
    rw [(minpoly.monic hxint).natDegree_map, hdeg]
  have hqe :
      q.eval x =
        x ^ 3 +
          algebraMap F E ((minpoly F x).coeff 2) * x ^ 2 +
          algebraMap F E ((minpoly F x).coeff 1) * x +
          algebraMap F E ((minpoly F x).coeff 0) := by
    rw [eval_monic_cubic q hqmonic hqdeg x]
    simp [q]
  have hqroot : q.eval x = 0 := by
    simpa [q, aeval_def] using (minpoly.aeval F x)
  rw [hqe] at hqroot
  rw [hnorm, map_neg]
  field_simp [hx0]
  linear_combination -hqroot

/-- The three actual derivative summands in a totally ramified cubic
extension have the three required congruence classes of orders.  Vanishing
intermediate coefficients are retained as explicit zero cases. -/
theorem cubic_derivative_term_orders
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (pi : E) (hpi : (ValuativeRel.valuation E).IsUniformizer pi)
    (a2 a1 : F) (e : ℤ)
    (hram : ramificationIndex F E = 3)
    (hchar : residueCharacteristic F = 3)
    (he : ord F (3 : F) = (e : WithTop ℤ)) :
    ord E (algebraMap F E (3 : F) * pi ^ 2) =
        (((3 * e + 2 : ℤ)) : WithTop ℤ) ∧
      (algebraMap F E ((2 : F) * a2) * pi = 0 ∨
        ∃ r : ℤ, ord E (algebraMap F E ((2 : F) * a2) * pi) =
          (((3 * r + 1 : ℤ)) : WithTop ℤ)) ∧
      (algebraMap F E a1 = 0 ∨
        ∃ s : ℤ, ord E (algebraMap F E a1) =
          (((3 * s : ℤ)) : WithTop ℤ)) := by
  have hpiord : ord E pi = (1 : WithTop ℤ) :=
    ord_uniformizer E hpi
  have hthreeNsmul (z : ℤ) :
      (3 : ℕ) • (z : WithTop ℤ) = (((3 * z : ℤ)) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul]
    norm_num
  have h0 :
      ord E (algebraMap F E (3 : F) * pi ^ 2) =
        (((3 * e + 2 : ℤ)) : WithTop ℤ) := by
    rw [ord_mul, ord_algebraMap, hram, he, ord_pow, hpiord]
    rw [hthreeNsmul]
    norm_num
  refine ⟨h0, ?_, ?_⟩
  · by_cases ha2 : a2 = 0
    · left
      simp [ha2]
    · right
      have h2ord : ord F (2 : F) = 0 := by
        have hlt : 2 < residueCharacteristic F := by omega
        simpa using
          (ord_natCast_eq_zero_of_lt_residueCharacteristic F (by omega) hlt)
      have ha2top : ord F a2 ≠ ⊤ := (ord_ne_top_iff F).2 ha2
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ha2top
      refine ⟨r, ?_⟩
      rw [ord_mul, ord_algebraMap, hram, ord_mul, h2ord, ← hr, hpiord]
      simp only [zero_add]
      rw [hthreeNsmul]
      norm_num
  · by_cases ha1 : a1 = 0
    · left
      simp [ha1]
    · right
      have ha1top : ord F a1 ≠ ⊤ := (ord_ne_top_iff F).2 ha1
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ha1top
      refine ⟨s, ?_⟩
      rw [ord_algebraMap, hram, ← hs]
      rw [hthreeNsmul]

/-- The derivative of the integral minimal polynomial maps to the derivative
of the field minimal polynomial.  This is the bridge from the different ideal
to normalized field order. -/
theorem integral_derivative_maps_to_field_derivative
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E]
    (pi : ringOfIntegers E) :
    algebraMap (ringOfIntegers E) E
        (aeval pi (derivative (minpoly (ringOfIntegers F) pi))) =
      aeval (algebraMap (ringOfIntegers E) E pi)
        (derivative
          (minpoly F (algebraMap (ringOfIntegers E) E pi))) := by
  letI : IsIntegralClosure (ringOfIntegers E)
      (ringOfIntegers F) E :=
    ringOfIntegers_isIntegralClosure F E
  have hpiInt : IsIntegral (ringOfIntegers F) pi :=
    IsIntegralClosure.isIntegral (ringOfIntegers F) E pi
  rw [minpoly.isIntegrallyClosed_eq_field_fractions F E hpiInt,
    derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]

/-- Separability makes the evaluated minimal-polynomial derivative nonzero. -/
theorem field_minpoly_derivative_ne_zero
    (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E]
    (x : E) :
    aeval x (derivative (minpoly F x)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero
    (minpoly.aeval F x)

/-- Field-valued form of the cubic derivative identity, after mapping the
coefficients of the minimal polynomial into the extension field. -/
theorem aeval_derivative_monic_cubic
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : F[X]) (hp : p.Monic) (hdeg : p.natDegree = 3) (x : E) :
    aeval x p.derivative =
      (3 : E) * x ^ 2 +
        (2 : E) * algebraMap F E (p.coeff 2) * x +
        algebraMap F E (p.coeff 1) := by
  let q : E[X] := p.map (algebraMap F E)
  have hqmonic : q.Monic := hp.map _
  have hqdeg : q.natDegree = 3 := by
    dsimp [q]
    rw [hp.natDegree_map, hdeg]
  have h := derivative_eval_monic_cubic q hqmonic hqdeg x
  change (p.derivative).eval₂ (algebraMap F E) x = _
  rw [eval₂_eq_eval_map, ← derivative_map]
  simpa [q] using h

/-- Valuation form of manuscript Lemma `lem:cubic-different-norm`.
For a totally ramified cubic extension in residue characteristic three, this
produces `e = v_F(3)` and the different exponent `d = v_E(f'_pi(pi))`,
proves `w=d-2 <= 3e`, and proves the norm quotient is congruent to one to
depth `w`.  The accompanying ideal equality identifies `d` with the
actual different of the extension. -/
theorem cubic_different_norm_depth
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    ∃ e d : ℤ,
      ord F (3 : F) = (e : WithTop ℤ) ∧
      ord E
          (aeval (pi : E)
            (derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ) ∧
      differentIdeal (ringOfIntegers F) (ringOfIntegers E) =
        Ideal.span
          {aeval pi
            (derivative (minpoly (ringOfIntegers F) pi))} ∧
      d - 2 ≤ 3 * e ∧
      (((d - 2 : ℤ)) : WithTop ℤ) ≤
        ord E
          (algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1) := by
  have hgen :=
    algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one
      F E hres pi hpi
  have hfield :
      Algebra.adjoin F ({(pi : E)} : Set E) = ⊤ :=
    field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi hgen
  have hfund :=
    finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hpi0 : (pi : E) ≠ 0 := hpi.ne_zero
  have h3top : ord F (3 : F) ≠ ⊤ := (ord_ne_top_iff F).2 h3ne
  obtain ⟨e, he0⟩ := WithTop.ne_top_iff_exists.mp h3top
  have he : ord F (3 : F) = (e : WithTop ℤ) := he0.symm
  have hdelta0 :
      aeval (pi : E) (derivative (minpoly F (pi : E))) ≠ 0 :=
    field_minpoly_derivative_ne_zero F E (pi : E)
  have hdtop :
      ord E (aeval (pi : E) (derivative (minpoly F (pi : E)))) ≠ ⊤ :=
    (ord_ne_top_iff E).2 hdelta0
  obtain ⟨d, hd0⟩ := WithTop.ne_top_iff_exists.mp hdtop
  have hd :
      ord E (aeval (pi : E) (derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ) := hd0.symm
  have hdiff :=
    differentIdeal_eq_span_derivative_of_monogenic F E pi hgen
  have hdeg :
      (minpoly F (pi : E)).natDegree = 3 :=
    minpoly_natDegree_eq_three F E (pi : E) hfield hdegree
  have hmonic : (minpoly F (pi : E)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (pi : E))
  let a2 : F := (minpoly F (pi : E)).coeff 2
  let a1 : F := (minpoly F (pi : E)).coeff 1
  let x0 : E := algebraMap F E (3 : F) * (pi : E) ^ 2
  let x1 : E := algebraMap F E ((2 : F) * a2) * (pi : E)
  let x2 : E := algebraMap F E a1
  have hmap2 : algebraMap F E (2 : F) = (2 : E) := by
    simpa using map_ofNat (algebraMap F E : F →+* E) 2
  have hmap3 : algebraMap F E (3 : F) = (3 : E) := by
    simpa using map_ofNat (algebraMap F E : F →+* E) 3
  have hdeltaExpr :
      aeval (pi : E) (derivative (minpoly F (pi : E))) =
        x0 + x1 + x2 := by
    rw [aeval_derivative_monic_cubic
      (minpoly F (pi : E)) hmonic hdeg (pi : E)]
    dsimp [x0, x1, x2, a2, a1]
    rw [map_mul, hmap2, hmap3]
  obtain ⟨h0, h1, h2⟩ :=
    cubic_derivative_term_orders F E (pi : E) hpi a2 a1 e
      hram hchar he
  have hsumOrd :
      ord E (x0 + x1 + x2) =
        min (min (ord E x0) (ord E x1)) (ord E x2) :=
    three_residue_classes_order_eq_min_of_zero_or
      E x0 x1 x2 e h0 h1 h2
  have hsumD : ord E (x0 + x1 + x2) = (d : WithTop ℤ) := by
    rw [← hdeltaExpr]
    exact hd
  have hle0 : (d : WithTop ℤ) ≤ ord E x0 := by
    rw [← hsumD, hsumOrd]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hdz0 : d ≤ 3 * e + 2 := by
    rw [h0] at hle0
    exact_mod_cast hle0
  have hbound : d - 2 ≤ 3 * e := by omega
  have hpiord : ord E (pi : E) = (1 : WithTop ℤ) :=
    ord_uniformizer E hpi
  have hthreeNsmul (z : ℤ) :
      (3 : ℕ) • (z : WithTop ℤ) = (((3 * z : ℤ)) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul]
    norm_num
  have h2ord : ord F (2 : F) = 0 := by
    have hlt : 2 < residueCharacteristic F := by omega
    simpa using
      (ord_natCast_eq_zero_of_lt_residueCharacteristic F (by omega) hlt)
  have hdepth2 :
      (((d - 2 : ℤ)) : WithTop ℤ) ≤
        ord E (algebraMap F E a2 / (pi : E)) := by
    by_cases ha2 : a2 = 0
    · simp [ha2]
    · have ha2top : ord F a2 ≠ ⊤ := (ord_ne_top_iff F).2 ha2
      obtain ⟨r, hr0⟩ := WithTop.ne_top_iff_exists.mp ha2top
      have hr : ord F a2 = (r : WithTop ℤ) := hr0.symm
      have hx1ord : ord E x1 =
          (((3 * r + 1 : ℤ)) : WithTop ℤ) := by
        dsimp [x1]
        rw [ord_mul, ord_algebraMap, hram, ord_mul, h2ord, hr, hpiord]
        simp only [zero_add]
        rw [hthreeNsmul]
        norm_num
      have hle1 : (d : WithTop ℤ) ≤ ord E x1 := by
        rw [← hsumD, hsumOrd]
        exact le_trans (min_le_left _ _) (min_le_right _ _)
      have hle1z : d ≤ 3 * r + 1 := by
        rw [hx1ord] at hle1
        exact_mod_cast hle1
      have hqord :
          ord E (algebraMap F E a2 / (pi : E)) =
            (((3 * r - 1 : ℤ)) : WithTop ℤ) := by
        rw [ord_div, ord_algebraMap, hram, hr, hpiord]
        rw [hthreeNsmul]
        norm_num
      rw [hqord]
      exact_mod_cast (show d - 2 ≤ 3 * r - 1 by omega)
  have hdepth1 :
      (((d - 2 : ℤ)) : WithTop ℤ) ≤
        ord E (algebraMap F E a1 / (pi : E) ^ 2) := by
    by_cases ha1 : a1 = 0
    · simp [ha1]
    · have ha1top : ord F a1 ≠ ⊤ := (ord_ne_top_iff F).2 ha1
      obtain ⟨s, hs0⟩ := WithTop.ne_top_iff_exists.mp ha1top
      have hs : ord F a1 = (s : WithTop ℤ) := hs0.symm
      have hx2ord : ord E x2 =
          (((3 * s : ℤ)) : WithTop ℤ) := by
        dsimp [x2]
        rw [ord_algebraMap, hram, hs]
        exact hthreeNsmul s
      have hle2 : (d : WithTop ℤ) ≤ ord E x2 := by
        rw [← hsumD, hsumOrd]
        exact min_le_right _ _
      have hle2z : d ≤ 3 * s := by
        rw [hx2ord] at hle2
        exact_mod_cast hle2
      have hqord :
          ord E (algebraMap F E a1 / (pi : E) ^ 2) =
            (((3 * s - 2 : ℤ)) : WithTop ℤ) := by
        rw [ord_div, ord_algebraMap, hram, hs, ord_pow, hpiord]
        rw [hthreeNsmul]
        norm_num
      rw [hqord]
      exact_mod_cast (show d - 2 ≤ 3 * s - 2 by omega)
  have herrorDepth :
      (((d - 2 : ℤ)) : WithTop ℤ) ≤
        ord E
          (algebraMap F E a2 / (pi : E) +
            algebraMap F E a1 / (pi : E) ^ 2) :=
    le_trans (le_min hdepth2 hdepth1)
      (ord_add E
        (algebraMap F E a2 / (pi : E))
        (algebraMap F E a1 / (pi : E) ^ 2))
  have hnorm :=
    cubic_norm_quotient_identity F E (pi : E) hfield hdegree hpi0
  have herr :
      algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1 =
        algebraMap F E a2 / (pi : E) +
          algebraMap F E a1 / (pi : E) ^ 2 := by
    rw [hnorm]
    dsimp [a2, a1]
    ring
  refine ⟨e, d, he, hd, hdiff, hbound, ?_⟩
  rw [herr]
  exact herrorDepth

end GL3LLC.CubicDifferent
