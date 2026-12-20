import GL3LLC.BoundaryTameSplittingCompletion2
import GL3LLC.Foundations
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# The boundary octic over local fields

The valuation balance gives the order of each root. Two roots with
the same initial form coincide, since their ratio would otherwise give
an extra factor in the maximal ideal. Separability also follows directly
by ruling out the scalar identity forced by a repeated root.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticOrder

open BoundaryTameSplittingCompletion2

theorem octic_monic {K : Type*} [CommRing K] (s N : K) :
    (integralBoundaryOctic s N).Monic := by
  apply Polynomial.Monic.of_mul_monic_left Polynomial.monic_X
  rw [← integralBoundaryAdditivePolynomial_eq_X_mul_octic]
  exact integralBoundaryAdditivePolynomial_monic s N

theorem octic_natDegree {K : Type*} [CommRing K] [Nontrivial K] (s N : K) :
    (integralBoundaryOctic s N).natDegree = 8 := by
  have h := integralBoundaryAdditivePolynomial_natDegree s N
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic,
    Polynomial.natDegree_X_mul (octic_monic s N).ne_zero] at h
  omega

theorem mem_rootSet_iff {K L : Type*} [Field K] [Field L] [Algebra K L] (s N : K) (x : L) :
    x ∈ (integralBoundaryOctic s N).rootSet L ↔
      x^8 + (algebraMap K L s)^3 * x^2 + (algebraMap K L N)^2 = 0 := by
  rw [Polynomial.mem_rootSet_of_ne (octic_monic s N).ne_zero]
  simp only [integralBoundaryOctic, map_add, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C]

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))

local notation "ι" => algebraMap F T
local notation "w" => ((ramificationIndex F T * m : ℕ):ℤ)

include hN in
theorem constant_order :
    ord T ((ι N)^2) = ((-2*w : ℤ) : WithTop ℤ) := by
  rw [ord_pow, ord_algebraMap, hN, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

include hs in
private theorem middle_mem {x : T} {r j : ℤ} (hr : ord T x = (r : WithTop ℤ))
    (hj : 2*j < -3*w + 4*r) : (ι s)^3 * x^2 ∈ lattice T (j+1) := by
  rcases hs with rfl | ⟨h, hm, hs⟩
  · simp
  have hw : w = 2*((ramificationIndex F T * h : ℕ):ℤ) := by
    rw [hm]
    push_cast
    ring
  rw [mem_lattice, ord_mul, ord_pow, ord_pow, ord_algebraMap, hs, hr,
    ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast at hw hj ⊢
  rw [hw] at hj
  ring_nf at hj ⊢
  omega

variable (x : T) (hx : x^8 + (algebraMap F T s)^3 * x^2 + (algebraMap F T N)^2 = 0)

include hN hs hx in
/-- The unique possible order forces the ramification divisibility. -/
theorem root_order :
    x ≠ 0 ∧ 4 ∣ ramificationIndex F T * m ∧
      ord T x = ((-((ramificationIndex F T * m / 4 : ℕ):ℤ) : ℤ) : WithTop ℤ) := by
  have hN2 := constant_order F T m N hN
  have h0 : x ≠ 0 := by
    intro hx0
    apply (ord_ne_top_iff T).mp (by rw [hN2]; exact WithTop.coe_ne_top)
    simpa [hx0] using hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff T).mpr h0)
  have h8 : ord T (x^8) = ((8*r : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_num
  have heq : 8*r = -2*w := by
    rcases lt_trichotomy (8*r) (-2*w) with h | h | h
    · have h₁ := middle_mem F T m s hs hr.symm (j := 8*r) (by omega)
      have h₂ : (ι N)^2 ∈ lattice T (8*r+1) := by
        rw [mem_lattice, hN2, WithTop.coe_le_coe]
        omega
      have hh := neg_mem_lattice T (add_mem_lattice T h₁ h₂)
      rw [show -((ι s)^3*x^2 + (ι N)^2) = x^8 by linear_combination -hx,
        mem_lattice, h8, WithTop.coe_le_coe] at hh
      omega
    · exact h
    · have h₁ : x^8 ∈ lattice T (-2*w+1) := by
        rw [mem_lattice, h8, WithTop.coe_le_coe]
        omega
      have h₂ := middle_mem F T m s hs hr.symm (j := -2*w) (by omega)
      have hh := neg_mem_lattice T (add_mem_lattice T h₁ h₂)
      rw [show -(x^8 + (ι s)^3*x^2) = (ι N)^2 by linear_combination -hx,
        mem_lattice, hN2, WithTop.coe_le_coe] at hh
      omega
  refine ⟨h0, by omega, ?_⟩
  rw [← hr, WithTop.coe_eq_coe]
  omega

variable [CharP (ResidueField F) 3]

include F in
/-- In the residue field the two factors specialize respectively
to two and to three. -/
private theorem ratio_factors (u : T) (hu : u - 1 ∈ lattice T 1) :
    u + 1 ≠ 0 ∧ u^6 + u^4 + u^2 ∈ lattice T 1 := by
  have h3 : (3 : ResidueField T) = 0 := by
    simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
      congrArg (extensionResidueMap F T) (CharP.cast_eq_zero (ResidueField F) 3)
  have hu0 : u ∈ lattice T 0 := by
    simpa only [sub_add_cancel] using add_mem_lattice T
      (lattice_antitone T (by decide : (0:ℤ) ≤ 1) hu) (by simp : (1:T) ∈ lattice T 0)
  let v : ringOfIntegers T := ⟨u, (mem_lattice_zero_iff T).mp hu0⟩
  have hv : residueMap T v = 1 := by
    rw [← map_one (residueMap T)]
    exact (residueMap_eq_residueMap_iff T v 1).mpr hu
  constructor
  · intro he
    have h := congrArg (residueMap T) (show v+1 = 0 from Subtype.ext he)
    rw [map_add, hv, map_one, map_zero] at h
    exact one_ne_zero (show (1 : ResidueField T) = 0 by linear_combination h3 - h)
  · have h : residueMap T (v^6 + v^4 + v^2) = 0 := by
      rw [map_add, map_add, map_pow, map_pow, map_pow, hv]
      linear_combination h3
    simpa [v] using (residueMap_eq_zero_iff T _).mp h

include hN hs hx in
/-- The initial form distinguishes all nonzero roots in any valued extension. -/
theorem root_unique (y : T) (hy : y^8 + (ι s)^3 * y^2 + (ι N)^2 = 0)
    (hxy : x/y - 1 ∈ lattice T 1) : x = y := by
  obtain ⟨hy0, hdiv, horder⟩ := root_order F T m N s hN hs y hy
  have hy8 : y^8 ∈ lattice T (-2*w) := by
    rw [mem_lattice, ord_pow, horder, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    norm_num
    omega
  let u := x/y
  have hux : u*y = x := div_mul_cancel₀ _ hy0
  obtain ⟨hplus, hsmall⟩ := ratio_factors F T u hxy
  have hprod : (u-1) * (u+1) * ((u^6 + u^4 + u^2) * y^8 - (ι N)^2) = 0 := by
    rw [← hux] at hx
    linear_combination hx - u^2 * hy
  have hlast : (u^6 + u^4 + u^2) * y^8 - (ι N)^2 ≠ 0 := by
    intro h
    have hmem := mul_mem_lattice T hsmall hy8
    rw [sub_eq_zero.mp h, mem_lattice, constant_order F T m N hN, WithTop.coe_le_coe] at hmem
    omega
  have hu : u = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hlast)).resolve_right hplus)
  rw [← hux, hu, one_mul]

private theorem two_order : ord F (2:F) = 0 := by
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  exact ord_natCast_eq_zero_of_lt_residueCharacteristic F
    (by decide : 0 < 2) (by rw [hchar]; decide)

include hN hs in
private theorem resultant_ne : 3^3 * s^12 ≠ 2^8 * N^6 := by
  have h3 : (3:F) ∈ lattice F 1 := by
    have h : residueMap F 3 = 0 := by
      rw [map_ofNat]
      exact CharP.cast_eq_zero (ResidueField F) 3
    exact (residueMap_eq_zero_iff F _).mp h
  have hs12 : s^12 ∈ lattice F (-6*(m:ℤ)) := by
    rcases hs with rfl | ⟨h, hm, hs⟩
    · simp
    rw [mem_lattice, ord_pow, hs, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    omega
  have h := mul_mem_lattice F (mul_mem_lattice F (mul_mem_lattice F h3 h3) h3) hs12
  intro heq
  rw [← pow_two, ← pow_succ, heq, mem_lattice, ord_mul, ord_pow, two_order F, smul_zero,
    zero_add, ord_pow, hN, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at h
  omega

open Polynomial

include hN hs in
/-- A multiple root forces the equality of two scalar quantities of
different orders, already in the base field. -/
theorem separable : (integralBoundaryOctic s N).Separable := by
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero]
  intro R _ _ _ t
  let i := algebraMap F R
  have hN0 : i N ≠ 0 := (map_ne_zero_iff i i.injective).mpr
    ((ord_ne_top_iff F).mp (by rw [hN]; exact WithTop.coe_ne_top))
  have h2 : (2:R) ≠ 0 := by
    rw [← map_ofNat i 2]
    exact (map_ne_zero_iff i i.injective).mpr
      ((ord_ne_top_iff F).mp (by rw [two_order F]; simp))
  by_cases hp : aeval t (integralBoundaryOctic s N) = 0
  · right
    intro hq
    have h : t^8 + (i s)^3*t^2 + (i N)^2 = 0 := by
      simpa only [integralBoundaryOctic, map_add, map_mul, map_pow, aeval_X, aeval_C] using hp
    have h' : 8*t^7 + (i s)^3*(2*t) = 0 := by
      rw [integralBoundaryOctic, derivative_add, derivative_add, derivative_mul,
        derivative_C, derivative_C, zero_mul, zero_add, add_zero,
        derivative_X_pow, derivative_X_pow] at hq
      simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_natCast, i, pow_one,
        Nat.reduceSub, Nat.cast_ofNat, map_ofNat] using hq
    have ht : t ≠ 0 := by
      intro ht0
      apply pow_ne_zero 2 hN0
      simpa [ht0] using h
    have h₁ : (i s)^3 = -4*t^6 := by
      apply mul_left_cancel₀ (mul_ne_zero h2 ht)
      linear_combination h'
    have h₂ : (i N)^2 = 3*t^8 := by
      rw [h₁] at h
      linear_combination h
    apply resultant_ne F m N s hN hs
    apply i.injective
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_ofNat, map_ofNat,
      show 12 = 3*4 from rfl, pow_mul (i s), show 6 = 2*3 from rfl, pow_mul (i N), h₁, h₂]
    ring
  · exact Or.inl hp

end GL3LLC.BoundaryOcticOrder
