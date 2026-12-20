import GL3LLC.CubicStationaryArithmetic
import GL3LLC.Foundations
import GL3LLC.StationaryCorrection
import GL3LLC.NonGaloisTraceLattice
import LanglandsFirstMainLemma.Lamprecht.FiniteDuality
import LanglandsFirstMainLemma.Ramification.TraceIdeals
import Mathlib.Tactic

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma
open HahnSeries

namespace GL3LLC.MixedStrictStationaryQC

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LaurentSupport
open GL3LLC.ResidualCharThree
open GL3LLC.NonGaloisTraceLattice

private theorem product_add_cross_card_three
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

private theorem cubic_norm_add_sub
    (F K L : Type*) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed L]
    (hdeg : Module.finrank F K = 3)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Algebra.norm F (x + y) - Algebra.norm F x - Algebra.norm F y =
      Algebra.norm F x * Algebra.trace F K (y / x) +
        Algebra.norm F y * Algebra.trace F K (x / y) := by
  classical
  apply (algebraMap F L).injective
  simp only [map_sub, map_add, map_mul]
  rw [Algebra.norm_eq_prod_embeddings F L,
    Algebra.norm_eq_prod_embeddings F L,
    Algebra.norm_eq_prod_embeddings F L]
  rw [← embeddingConjugates_sum F K L (y / x),
    ← embeddingConjugates_sum F K L (x / y)]
  have hcard : Fintype.card (K →ₐ[F] L) = 3 := by
    have hc := embeddingConjugates_card F K L x
    simpa [embeddingConjugates, conjugate, hdeg] using hc
  have hcross := product_add_cross_card_three hcard
      (fun σ : K →ₐ[F] L => σ x)
      (fun σ : K →ₐ[F] L => σ y)
      (fun σ => by simpa using σ.injective.ne hx)
      (fun σ => by simpa using σ.injective.ne hy)
  simpa [embeddingConjugates, conjugate, map_add, map_div₀] using hcross

private theorem norm_add_sub_eq_cross
    (F K L : Type*) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [IsAlgClosed L]
    (hdeg : Module.finrank F K = 3)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Algebra.norm F (x + y) = Algebra.norm F x + Algebra.norm F y +
      (Algebra.norm F x * Algebra.trace F K (y / x) +
        Algebra.norm F y * Algebra.trace F K (x / y)) := by
  have h := cubic_norm_add_sub F K L hdeg x y hx hy
  linear_combination h

/- The integer part of the strict-range estimate.  The quotient depth is the
   one in the manuscript: the trace ideal contributes
   `((s-r)+(w+2))/3`. -/
theorem strict_cross_term_depth
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    {r s : ℤ}
    (hr : (statDepth m w d : ℤ) ≤ r)
    (hs : (statDepth m w d : ℤ) ≤ s) :
    (d : ℤ) + 1 ≤ r + (s - r + (w : ℤ) + 2) / 3 := by
  have hrange := low_stationary_correction_range
    (m := m) (w := w) (d := d)
    (by omega) hw hmw hm3w hprime hj
  have hgap : d - statDepth m w d < (w + 2) / 3 := by
    omega
  have hbase : (d : ℤ) + 1 ≤
      (statDepth m w d : ℤ) + ((w + 2 : Nat) : ℤ) / 3 := by
    omega
  omega

/- The trace/norm lattice estimate.  The only field-theoretic input here is
   the standard exact trace-image bound; it is stated explicitly so the
   proof cannot silently assume the desired q_c certificate. -/
theorem norm_cross_term_mem_lattice
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [IsGalois F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hdiff : differentExponent F E = w + 2)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hgen : Algebra.adjoin (ringOfIntegers F)
      ({pi} : Set (ringOfIntegers E)) = ⊤)
    {x y : E} (hx : x ∈ lattice E (statDepth m w d : ℤ))
    (hy : y ∈ lattice E (statDepth m w d : ℤ)) :
    Algebra.norm F x * Algebra.trace F E (y / x) ∈
        lattice F ((d + 1 : Nat) : ℤ) ∧
    Algebra.norm F y * Algebra.trace F E (x / y) ∈
        lattice F ((d + 1 : Nat) : ℤ) := by
  classical
  by_cases hx0 : x = 0
  · subst x
    simp
  by_cases hy0 : y = 0
  · subst y
    simp
  have hxordtop : ord E x ≠ ⊤ := (ord_ne_top_iff E).2 hx0
  have hyordtop : ord E y ≠ ⊤ := (ord_ne_top_iff E).2 hy0
  obtain ⟨r, hrord⟩ := WithTop.ne_top_iff_exists.mp hxordtop
  obtain ⟨s, hsord⟩ := WithTop.ne_top_iff_exists.mp hyordtop
  have hrj : (statDepth m w d : ℤ) ≤ r := by
    rw [mem_lattice] at hx
    have hxtop :
        ((statDepth m w d : ℤ) : WithTop ℤ) ≤ (r : WithTop ℤ) := by
      simpa [hrord] using hx
    exact WithTop.coe_le_coe.mp hxtop
  have hsj : (statDepth m w d : ℤ) ≤ s := by
    rw [mem_lattice] at hy
    have hytop :
        ((statDepth m w d : ℤ) : WithTop ℤ) ≤ (s : WithTop ℤ) := by
      simpa [hsord] using hy
    exact WithTop.coe_le_coe.mp hytop
  have hdepth := strict_cross_term_depth hw hmw hm3w hprime hj hrj hsj
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hnormx : Algebra.norm F x ∈ lattice F (r : ℤ) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul, hrord]
  have hnormy : Algebra.norm F y ∈ lattice F (s : ℤ) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul, hsord]
  have htraceyx : Algebra.trace F E (y / x) ∈
      lattice F ((s - r + (w + 2 : Nat) : ℤ) / 3) := by
    rw [← hdiff]
    have hmem : y / x ∈ lattice E (s - r : ℤ) := by
      rw [mem_lattice, ord_div, ← hrord, ← hsord]
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have htr := trace_mem_lattice_floor F E pi hpi hgen
      (s - r : ℤ) hmem
    simpa [hram] using htr
  have htracexy : Algebra.trace F E (x / y) ∈
      lattice F ((r - s + (w + 2 : Nat) : ℤ) / 3) := by
    rw [← hdiff]
    have hmem : x / y ∈ lattice E (r - s : ℤ) := by
      rw [mem_lattice, ord_div, ← hsord, ← hrord]
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have htr := trace_mem_lattice_floor F E pi hpi hgen
      (r - s : ℤ) hmem
    simpa [hram] using htr
  constructor
  · have hmul := mul_mem_lattice F hnormx htraceyx
    have hw2 : ((w + 2 : Nat) : ℤ) = (w : ℤ) + 2 := by omega
    have htwo : ((2 : Nat) : ℤ) = (2 : ℤ) := by norm_num
    have hle : (d + 1 : ℤ) ≤
        r + (s - r + (w + 2 : Nat) : ℤ) / 3 := by
      convert hdepth using 1
      rw [Nat.cast_add, htwo, add_assoc]
    have hmul' :
        Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F (r + (s - r + (w + 2 : Nat) : ℤ) / 3) := by
      convert hmul using 1
    exact lattice_antitone F hle hmul'

  · have hdepth' := strict_cross_term_depth hw hmw hm3w hprime hj hsj hrj
    have hmul := mul_mem_lattice F hnormy htracexy
    have hw2 : ((w + 2 : Nat) : ℤ) = (w : ℤ) + 2 := by omega
    have htwo : ((2 : Nat) : ℤ) = (2 : ℤ) := by norm_num
    have hle : (d + 1 : ℤ) ≤
        s + (r - s + (w + 2 : Nat) : ℤ) / 3 := by
      convert hdepth' using 1
      rw [Nat.cast_add, htwo, add_assoc]
    have hmul' :
        Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F (s + (r - s + (w + 2 : Nat) : ℤ) / 3) := by
      convert hmul using 1
    exact lattice_antitone F hle hmul'

/- The same cross-term estimate without a Galois hypothesis.  The caller
   supplies the separable different exponent through the derivative of the
   minimal polynomial; this is precisely the non-Galois trace-lattice input
   used by the normalized stationary argument. -/
theorem norm_cross_term_mem_lattice_separable
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [Algebra.IsSeparable F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (π : ringOfIntegers E)
    (hπ : (ValuativeRel.valuation E).IsUniformizer (π : E))
    (D : ℤ)
    (hD : D = (w : ℤ) + 2)
    (hδord : ord E (Polynomial.aeval (π : E)
        (Polynomial.derivative (minpoly F (π : E)))) =
      (D : WithTop ℤ))
    {x y : E} (hx : x ∈ lattice E (statDepth m w d : ℤ))
    (hy : y ∈ lattice E (statDepth m w d : ℤ)) :
    Algebra.norm F x * Algebra.trace F E (y / x) ∈
        lattice F ((d + 1 : Nat) : ℤ) ∧
    Algebra.norm F y * Algebra.trace F E (x / y) ∈
        lattice F ((d + 1 : Nat) : ℤ) := by
  classical
  by_cases hx0 : x = 0
  · subst x
    simp
  by_cases hy0 : y = 0
  · subst y
    simp
  have hxordtop : ord E x ≠ ⊤ := (ord_ne_top_iff E).2 hx0
  have hyordtop : ord E y ≠ ⊤ := (ord_ne_top_iff E).2 hy0
  obtain ⟨r, hrord⟩ := WithTop.ne_top_iff_exists.mp hxordtop
  obtain ⟨s, hsord⟩ := WithTop.ne_top_iff_exists.mp hyordtop
  have hrj : (statDepth m w d : ℤ) ≤ r := by
    rw [mem_lattice] at hx
    have hxtop :
        ((statDepth m w d : ℤ) : WithTop ℤ) ≤ (r : WithTop ℤ) := by
      simpa [hrord] using hx
    exact WithTop.coe_le_coe.mp hxtop
  have hsj : (statDepth m w d : ℤ) ≤ s := by
    rw [mem_lattice] at hy
    have hytop :
        ((statDepth m w d : ℤ) : WithTop ℤ) ≤ (s : WithTop ℤ) := by
      simpa [hsord] using hy
    exact WithTop.coe_le_coe.mp hytop
  have hdepth := strict_cross_term_depth hw hmw hm3w hprime hj hrj hsj
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hnormx : Algebra.norm F x ∈ lattice F (r : ℤ) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul, hrord]
  have hnormy : Algebra.norm F y ∈ lattice F (s : ℤ) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul, hsord]
  have htraceyx : Algebra.trace F E (y / x) ∈
      lattice F ((s - r + (w + 2 : Nat) : ℤ) / 3) := by
    have hmem : y / x ∈ lattice E (s - r : ℤ) := by
      rw [mem_lattice, ord_div, ← hrord, ← hsord]
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have htr := trace_mem_lattice_floor_of_separable_stationary
      F E hres π hπ w D hD hδord hmem
    simpa [hram, add_assoc, add_comm, add_left_comm] using htr
  have htracexy : Algebra.trace F E (x / y) ∈
      lattice F ((r - s + (w + 2 : Nat) : ℤ) / 3) := by
    have hmem : x / y ∈ lattice E (r - s : ℤ) := by
      rw [mem_lattice, ord_div, ← hsord, ← hrord]
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have htr := trace_mem_lattice_floor_of_separable_stationary
      F E hres π hπ w D hD hδord hmem
    simpa [hram, add_assoc, add_comm, add_left_comm] using htr
  constructor
  · have hmul := mul_mem_lattice F hnormx htraceyx
    have htwo : ((2 : Nat) : ℤ) = (2 : ℤ) := by norm_num
    have hle : (d + 1 : ℤ) ≤
        r + (s - r + (w + 2 : Nat) : ℤ) / 3 := by
      convert hdepth using 1
      rw [Nat.cast_add, htwo, add_assoc]
    have hmul' :
        Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F (r + (s - r + (w + 2 : Nat) : ℤ) / 3) := by
      convert hmul using 1
    exact lattice_antitone F hle hmul'
  · have hdepth' := strict_cross_term_depth hw hmw hm3w hprime hj hsj hrj
    have hmul := mul_mem_lattice F hnormy htracexy
    have htwo : ((2 : Nat) : ℤ) = (2 : ℤ) := by norm_num
    have hle : (d + 1 : ℤ) ≤
        s + (r - s + (w + 2 : Nat) : ℤ) / 3 := by
      convert hdepth' using 1
      rw [Nat.cast_add, htwo, add_assoc]
    have hmul' :
        Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F (s + (r - s + (w + 2 : Nat) : ℤ) / 3) := by
      convert hmul using 1
    exact lattice_antitone F hle hmul'

/- The valuation estimate is exactly what turns the cubic norm polynomial into
   an additive phase.  The proof keeps the two ingredients separate: the
   previous theorem supplies the cross-term lattice, while `cubic_norm_add_sub`
   supplies the algebraic identity. -/
theorem strict_norm_phase_additive
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {m w d : Nat} (hdeg : Module.finrank F E = 3)
    (psiF : LocalAddCharData F) (hpsiF : psiF.conductor = -1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (hcross : ∀ x y : E,
      x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F ((d + 1 : Nat) : ℤ) ∧
      Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F ((d + 1 : Nat) : ℤ))
    (hnormDeep : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      Algebra.norm F z ∈ lattice F ((d + 1 : Nat) : ℤ)) :
    (∀ x y : E, x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      psiF.character (c * Algebra.norm F (x + y)) =
        psiF.character (c * Algebra.norm F x) *
          psiF.character (c * Algebra.norm F y)) ∧
    (∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      psiF.character (c * Algebra.norm F z) = 1) := by
  have hmul_depth {u : F} (hu : u ∈ lattice F ((d + 1 : Nat) : ℤ)) :
      c * u ∈ lattice F 1 := by
    have hc' : c ∈ lattice F (-(d : ℤ)) := by
      rw [mem_lattice, hc]
      change ((-(d : ℤ)) : WithTop ℤ) ≤ ((-(d : ℤ)) : WithTop ℤ)
      exact le_rfl
    have hmul := mul_mem_lattice F hc' hu
    rw [show (-(d : ℤ)) + ((d + 1 : Nat) : ℤ) = 1 by omega] at hmul
    exact hmul
  have htriv {u : F} (hu : u ∈ lattice F ((d + 1 : Nat) : ℤ)) :
      psiF.character (c * u) = 1 := by
    have hcnd : -psiF.conductor = (1 : ℤ) := by
      rw [hpsiF]
      norm_num
    have hmul' : c * u ∈ lattice F (-psiF.conductor) := by
      simpa [hcnd] using hmul_depth hu
    exact psiF.isConductor.trivial _ hmul'
  constructor
  · intro x y hx hy
    by_cases hx0 : x = 0
    · subst x
      simp
    by_cases hy0 : y = 0
    · subst y
      simp
    have hcrossxy := hcross x y hx hy
    have hnorm := norm_add_sub_eq_cross F E (AlgebraicClosure F)
      hdeg x y hx0 hy0
    rw [hnorm]
    have hrewrite : c *
        (Algebra.norm F x + Algebra.norm F y +
          (Algebra.norm F x * Algebra.trace F E (y / x) +
            Algebra.norm F y * Algebra.trace F E (x / y))) =
        c * Algebra.norm F x + c * Algebra.norm F y +
          c * (Algebra.norm F x * Algebra.trace F E (y / x) +
            Algebra.norm F y * Algebra.trace F E (x / y)) := by ring
    rw [hrewrite, ContinuousAddChar.map_add_eq_mul,
      ContinuousAddChar.map_add_eq_mul]
    have hcrosssum := add_mem_lattice F hcrossxy.1 hcrossxy.2
    rw [htriv hcrosssum]
    simp
  · intro z hz
    exact htriv (hnormDeep z hz)

/- A representative-free additive character on the critical quotient. -/
noncomputable def phaseQuotientAddChar
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    {j n : ℤ} (hjn : j ≤ n)
    (phase : E → ℂˣ) (hzero : phase 0 = 1)
    (hadd : ∀ x y : E,
      x ∈ lattice E j → y ∈ lattice E j → phase (x + y) = phase x * phase y)
    (htriv : ∀ z : E, z ∈ lattice E n → phase z = 1) :
    AddChar (LatticeQuotient E j n hjn) ℂ := by
  let f : lattice E j → ℂ := fun x => (phase (x : E) : ℂ)
  have hf : ∀ (x y : lattice E j),
      CongruentAtDepth n (x : E) (y : E) → f x = f y := by
    intro x y hxy
    have hz : (x : E) - (y : E) ∈ lattice E n :=
      (congruentAtDepth_iff_sub_mem_lattice E n (x : E) (y : E)).1 hxy
    have hzj : (x : E) - (y : E) ∈ lattice E j :=
      lattice_antitone E hjn hz
    have ha := hadd (y : E) ((x : E) - (y : E)) y.property hzj
    rw [show (y : E) + ((x : E) - (y : E)) = (x : E) by ring,
      htriv ((x : E) - (y : E)) hz] at ha
    simpa [f] using congrArg (fun z : ℂˣ => (z : ℂ)) ha
  refine
    { toFun := latticeQuotientLift E hjn f hf
      map_zero_eq_one' := ?_
      map_add_eq_mul' := ?_ }
  · change latticeQuotientLift E hjn f hf
      (latticeQuotientMk E hjn (0 : lattice E j)) = 1
    rw [latticeQuotientLift_mk]
    simpa [f] using hzero
  · intro x y
    obtain ⟨x, rfl⟩ := latticeQuotientMk_surjective E hjn x
    obtain ⟨y, rfl⟩ := latticeQuotientMk_surjective E hjn y
    rw [← latticeQuotientMk_add, latticeQuotientLift_mk,
      latticeQuotientLift_mk, latticeQuotientLift_mk]
    change (phase ((x : E) + (y : E)) : ℂ) = _
    rw [hadd (x : E) (y : E) x.property y.property]
    rfl

theorem phaseQuotientAddChar_apply_mk
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    {j n : ℤ} (hjn : j ≤ n)
    (phase : E → ℂˣ) (hzero : phase 0 = 1)
    (hadd : ∀ x y : E,
      x ∈ lattice E j → y ∈ lattice E j → phase (x + y) = phase x * phase y)
    (htriv : ∀ z : E, z ∈ lattice E n → phase z = 1)
    (x : lattice E j) :
    phaseQuotientAddChar E hjn phase hzero hadd htriv
      (latticeQuotientMk E hjn x) = (phase (x : E) : ℂ) := by
  dsimp [phaseQuotientAddChar]
  simp only [AddChar.coe_mk]
  change latticeQuotientLift E hjn _ _ (latticeQuotientMk E hjn x) = _
  rw [latticeQuotientLift_mk]

/- Finite additive duality now produces the single coefficient class, and a
   chosen lattice representative gives the requested local-field q_c. -/
theorem exists_strict_qc
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [IsGalois F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hdiff : differentExponent F E = w + 2)
    (psiF : LocalAddCharData F) (hpsiF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hpsiE : psiE.conductor = (w : ℤ) - 1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hgen : Algebra.adjoin (ringOfIntegers F)
      ({pi} : Set (ringOfIntegers E)) = ⊤) :
    ∃ q_c : E,
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q_c * x) =
          psiF.character (c * Algebra.norm F x) := by
  have hjd : (statDepth m w d : ℤ) ≤ ((d + 1 : Nat) : ℤ) := by omega
  let hcoeff : (1 - (w : ℤ)) - ((d + 1 : Nat) : ℤ) ≤
      (1 - (w : ℤ)) - (statDepth m w d : ℤ) := by omega
  let hΓ : ord E (1 : E) =
      ((1 - (w : ℤ) + psiE.conductor : ℤ) : WithTop ℤ) := by
    simp [hpsiE]
  have hcross : ∀ x y : E,
      x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F ((d + 1 : Nat) : ℤ) ∧
      Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F ((d + 1 : Nat) : ℤ) := by
    intro x y hx hy
    exact norm_cross_term_mem_lattice F E hw hmw hm3w hprime hj hdeg hres hdiff
      pi hpi hgen hx hy
  have hnormDeep : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      Algebra.norm F z ∈ lattice F ((d + 1 : Nat) : ℤ) := by
    intro z hz
    rw [mem_lattice, ord_norm, hres, one_nsmul]
    rw [mem_lattice] at hz
    exact hz
  have hphase := strict_norm_phase_additive F E hdeg psiF hpsiF c hc
    hcross hnormDeep
  let phase : E → ℂˣ := fun x =>
    psiF.character (c * Algebra.norm F x)
  have hzero : phase 0 = 1 := by
    simp [phase]
  have hadd : ∀ x y : E,
      x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      phase (x + y) = phase x * phase y := by
    intro x y hx hy
    exact hphase.1 x y hx hy
  have htriv : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      phase z = 1 := by
    intro z hz
    exact hphase.2 z hz
  let Φ : AddChar
      (LatticeQuotient E (statDepth m w d : ℤ) ((d + 1 : Nat) : ℤ) hjd) ℂ :=
    phaseQuotientAddChar E hjd phase hzero hadd htriv
  let e := lamprechtPairingLeftEquiv E psiE hjd (1 : Eˣ) hΓ
  let qclass := e.symm Φ
  obtain ⟨q₀, hq₀⟩ := latticeQuotientMk_surjective E hcoeff qclass
  refine ⟨(q₀ : E), ?_, ?_⟩
  · have hpow :
        (1 - (w : ℤ) - ((d + 1 : Nat) : ℤ)) = -((w : ℤ) + d) := by
      norm_num [Nat.cast_add]
      ring
    rw [← hpow]
    exact q₀.property
  · intro x hx
    let xq : LatticeQuotient E (statDepth m w d : ℤ)
        ((d + 1 : Nat) : ℤ) hjd :=
      latticeQuotientMk E hjd ⟨x, hx⟩
    have heq : e (latticeQuotientMk E hcoeff q₀) = Φ := by
      rw [hq₀]
      exact e.apply_symm_apply Φ
    have hev := congrArg (fun χ : AddChar
        (LatticeQuotient E (statDepth m w d : ℤ) ((d + 1 : Nat) : ℤ) hjd) ℂ => χ xq) heq
    rw [lamprechtPairingLeftEquiv_apply, lamprechtPairingLeft_apply,
      lamprechtPairing_mk_mk] at hev
    let qval : E := q₀.1
    have hΦx : Φ xq = (phase x : ℂ) := by
      dsimp [Φ, xq]
      exact phaseQuotientAddChar_apply_mk E hjd phase hzero hadd htriv
        ⟨x, hx⟩
    rw [hΦx] at hev
    apply Units.ext
    simpa [qval, phase, div_eq_mul_inv] using hev

/- The same finite-duality construction with the non-Galois trace lattice
   certificate.  The derivative-order hypothesis is kept explicit: it is the
   caller-side bridge from the manuscript's different exponent to the
   separable different exponent used by `trace_mem_lattice_floor_of_separable`.
   No Galois hypothesis is used in this variant. -/
theorem exists_strict_qc_separable
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (psiF : LocalAddCharData F) (hpsiF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hpsiE : psiE.conductor = (w : ℤ) - 1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (D : ℤ)
    (hD : D = (w : ℤ) + 2)
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      (D : WithTop ℤ)) :
    ∃ q_c : E,
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q_c * x) =
          psiF.character (c * Algebra.norm F x) := by
  have hjd : (statDepth m w d : ℤ) ≤ ((d + 1 : Nat) : ℤ) := by omega
  let hcoeff : (1 - (w : ℤ)) - ((d + 1 : Nat) : ℤ) ≤
      (1 - (w : ℤ)) - (statDepth m w d : ℤ) := by omega
  let hΓ : ord E (1 : E) =
      ((1 - (w : ℤ) + psiE.conductor : ℤ) : WithTop ℤ) := by
    simp [hpsiE]
  have hcross : ∀ x y : E,
      x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      Algebra.norm F x * Algebra.trace F E (y / x) ∈
          lattice F ((d + 1 : Nat) : ℤ) ∧
      Algebra.norm F y * Algebra.trace F E (x / y) ∈
          lattice F ((d + 1 : Nat) : ℤ) := by
    intro x y hx hy
    exact norm_cross_term_mem_lattice_separable F E hw hmw hm3w hprime hj
      hdeg hres pi hpi D hD hδord hx hy
  have hnormDeep : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      Algebra.norm F z ∈ lattice F ((d + 1 : Nat) : ℤ) := by
    intro z hz
    rw [mem_lattice, ord_norm, hres, one_nsmul]
    rw [mem_lattice] at hz
    exact hz
  have hphase := strict_norm_phase_additive F E hdeg psiF hpsiF c hc
    hcross hnormDeep
  let phase : E → ℂˣ := fun x =>
    psiF.character (c * Algebra.norm F x)
  have hzero : phase 0 = 1 := by
    simp [phase]
  have hadd : ∀ x y : E,
      x ∈ lattice E (statDepth m w d : ℤ) →
      y ∈ lattice E (statDepth m w d : ℤ) →
      phase (x + y) = phase x * phase y := by
    intro x y hx hy
    exact hphase.1 x y hx hy
  have htriv : ∀ z : E, z ∈ lattice E ((d + 1 : Nat) : ℤ) →
      phase z = 1 := by
    intro z hz
    exact hphase.2 z hz
  let Φ : AddChar
      (LatticeQuotient E (statDepth m w d : ℤ) ((d + 1 : Nat) : ℤ) hjd) ℂ :=
    phaseQuotientAddChar E hjd phase hzero hadd htriv
  let e := lamprechtPairingLeftEquiv E psiE hjd (1 : Eˣ) hΓ
  let qclass := e.symm Φ
  obtain ⟨q₀, hq₀⟩ := latticeQuotientMk_surjective E hcoeff qclass
  refine ⟨(q₀ : E), ?_, ?_⟩
  · have hpow :
        (1 - (w : ℤ) - ((d + 1 : Nat) : ℤ)) = -((w : ℤ) + d) := by
      norm_num [Nat.cast_add]
      ring
    rw [← hpow]
    exact q₀.property
  · intro x hx
    let xq : LatticeQuotient E (statDepth m w d : ℤ)
        ((d + 1 : Nat) : ℤ) hjd :=
      latticeQuotientMk E hjd ⟨x, hx⟩
    have heq : e (latticeQuotientMk E hcoeff q₀) = Φ := by
      rw [hq₀]
      exact e.apply_symm_apply Φ
    have hev := congrArg (fun χ : AddChar
        (LatticeQuotient E (statDepth m w d : ℤ) ((d + 1 : Nat) : ℤ) hjd) ℂ => χ xq) heq
    rw [lamprechtPairingLeftEquiv_apply, lamprechtPairingLeft_apply,
      lamprechtPairing_mk_mk] at hev
    let qval : E := q₀.1
    have hΦx : Φ xq = (phase x : ℂ) := by
      dsimp [Φ, xq]
      exact phaseQuotientAddChar_apply_mk E hjd phase hzero hadd htriv
        ⟨x, hx⟩
    rw [hΦx] at hev
    apply Units.ext
    simpa [qval, phase, div_eq_mul_inv] using hev

/- A caller-facing form using the manuscript's existing different exponent.
   The displayed derivative equality is intentionally an explicit bridge
   hypothesis; it is not derivable from the numerical equality alone without
   the cited integral-basis/different theorem. -/
theorem exists_strict_qc_separable_of_differentExponent
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {m w d : Nat}
    (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hj : statDepth m w d ≤ d)
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hdiff : differentExponent F E = w + 2)
    (psiF : LocalAddCharData F) (hpsiF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hpsiE : psiE.conductor = (w : ℤ) - 1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hδord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      ((differentExponent F E : ℤ) : WithTop ℤ)) :
    ∃ q_c : E,
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q_c * x) =
          psiF.character (c * Algebra.norm F x) := by
  have hD : (differentExponent F E : ℤ) = (w : ℤ) + 2 := by
    exact_mod_cast hdiff
  exact exists_strict_qc_separable F E hw hmw hm3w hprime hj hdeg hres
    psiF hpsiF psiE hpsiE c hc pi hpi (differentExponent F E : ℤ) hD hδord

/- The already-proved formal endpoint to which the field certificate must
   eventually be identified.  No field/formal-coordinate equality is claimed
   here; that is the remaining obstruction to the full manuscript lemma. -/
theorem formal_stationary_residue_endpoint
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩) (hD : D ≠ 0)
    (hAW : A ^ 3 = W) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) =
      absoluteTraceAddCharThreeUnits k psi0 (-
        logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : k⸨X⸩) * phase m a C * D))) := by
  exact GL3LLC.StationaryCorrection.stationaryCorrection_residue_bridge_absoluteTrace
    psi0 m hm a ha A W C D hD hAW

end GL3LLC.MixedStrictStationaryQC
