import GL3LLC.BoundaryOcticProjective
import GL3LLC.CubicTwistResidue

/-!
# The primed residue quartic after tame base change

A unit whose residue squares to one leaves the scaled middle coefficient
unchanged and multiplies the scaled constant by its residue. Thus it
preserves the quartic. The negative of every projective root is a square.
-/

open Polynomial LanglandsFirstMainLemma

namespace GL3LLC.BoundaryPrimedQuartic

open BoundaryOcticPlane BoundaryConstruction BoundaryTameSplittingCompletion2
open CubicTwistResidue

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ : T))
  (u : ringOfIntegers T) (hε : residueMap T u ^ 2 = 1)

local notation "N₁" => (u:T)^3 * algebraMap F T N
local notation "s₁" => (u:T)^2 * algebraMap F T s
local notation "ε" => residueMap T u

include hε in
theorem unit_order : ord T (u:T) = 0 := by
  have h : ε ≠ 0 := fun he => by simp [he] at hε
  rw [Ne, residueMap_eq_zero_iff, mem_lattice] at h
  exact (withTopInt_le_and_not_succ_le_iff_eq 0 _).mp
    ⟨(ord_nonneg_iff_mem_integer T _).mpr u.property, h⟩

include hN hb hε in
theorem N_order : ord T N₁ = ((-((4*b:ℕ):ℤ):ℤ):WithTop ℤ) := by
  rw [ord_mul, ord_pow, unit_order T u hε, smul_zero, zero_add, ord_algebraMap, hN,
    ← WithTop.coe_nsmul, WithTop.coe_eq_coe, ← hb, nsmul_eq_mul, Nat.cast_mul, mul_neg]

include hs hb hε in
theorem s_order : s₁ = 0 ∨ ord T s₁ = ((-((2*b:ℕ):ℤ):ℤ):WithTop ℤ) := by
  rcases hs with h | ⟨h, hm, ho⟩
  · left; rw [h, map_zero, mul_zero]
  right
  have hh : ramificationIndex F T * h = 2*b := by
    rw [hm, mul_left_comm] at hb
    omega
  rw [ord_mul, ord_pow, unit_order T u hε, smul_zero, zero_add, ord_algebraMap, ho,
    ← WithTop.coe_nsmul, WithTop.coe_eq_coe, ← hh, nsmul_eq_mul, Nat.cast_mul, mul_neg]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ hb in
theorem scale_order : ord T ((ϖ:T)^b) =
    (((ramificationIndex F T * m / 4 : ℕ):ℤ):WithTop ℤ) := by
  rw [hb, Nat.mul_div_cancel_left _ (by decide : 0 < 4), ord_pow, ord_uniformizer T hϖ]
  simp

variable [CharP (ResidueField F) 3] [IsSplittingField F T (integralBoundaryOctic s N)]
  (hN' : ord T ((u:T)^3 * algebraMap F T N) = ((-((4*b:ℕ):ℤ):ℤ):WithTop ℤ))

local notation "H" => scale_order F T m b hb ϖ hϖ
local notation "S₀" => scaledS F T m N s hN hs ((ϖ:T)^b) H
local notation "B₀" => scaledB F T m N s hN hs ((ϖ:T)^b) H
local notation "B₁" => residueMap T (leadingUnit T ϖ hϖ (4*b) N₁ hN')

include hε in
theorem leading_B : B₁ = ε * B₀ := by
  have he : ε^3 = ε := by rw [show 3 = 2+1 from rfl, pow_succ, hε, one_mul]
  rw [← he, scaledB, reduce, ← map_pow, ← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  change N₁ * (ϖ:T)^(4*b) = (u:T)^3 * (algebraMap F T N * ((ϖ:T)^b)^4)
  rw [Nat.mul_comm 4 b, pow_mul, mul_assoc]

include hε in
/-- The residue ratio for any chosen projective coordinate. -/
theorem primed_ratio (y : ResidueField T) : y^2 / B₁ = ε * (y^2 / B₀) := by
  have he : ε ≠ 0 := fun he => by simp [he] at hε
  rw [leading_B F T m N s hN hs b hb ϖ hϖ u hε hN', div_mul_eq_div_div_swap]
  apply (div_eq_iff he).mpr
  rw [mul_comm _ ε, ← mul_assoc, ← pow_two, hε, one_mul]

include hε in
theorem leading_s (v : ringOfIntegers T) (hv : (v:T) = s₁ * (ϖ:T)^(2*b)) :
    residueMap T v = S₀ := by
  rw [← one_mul S₀, ← hε, scaledS, reduce, ← map_pow, ← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  change (v:T) = (u:T)^2 * (algebraMap F T s * ((ϖ:T)^b)^2)
  rw [hv, Nat.mul_comm 2 b, pow_mul, mul_assoc]

include hε in
theorem leading_B_sq : B₁^2 = B₀^2 := by
  rw [leading_B F T m N s hN hs b hb ϖ hϖ u hε hN', mul_pow, hε, one_mul]

variable [CharP (ResidueField T) 3]

local notation "R" => Polynomial.rootSet (integralBoundaryOctic s N) T
local notation "D" => digit F T m N s hN hs ((ϖ:T)^b) H

include hN hs hb hε in
theorem primed_splits (v : ringOfIntegers T) (hv : (v:T) = s₁ * (ϖ:T)^(2*b)) :
    (boundaryQuartic (residueMap T v) B₁).Splits := by
  rw [boundaryQuartic, leading_s F T m N s hN hs b hb ϖ hϖ u hε v hv,
    leading_B_sq F T m N s hN hs b hb ϖ hϖ u hε hN']
  exact (projective F T m N s hN hs ((ϖ:T)^b) H).2.2.1

include hε in
/-- Every primed projective root comes from a rescaled octic digit. -/
theorem primed_correspondence (v : ringOfIntegers T) (hv : (v:T) = s₁ * (ϖ:T)^(2*b))
    (y : ResidueField T) :
    y^4 - residueMap T v * y^3 + B₁^2 = 0 ↔
      ∃ x : R, y = residueMap T v + (ε * D x)^2 := by
  rw [leading_s F T m N s hN hs b hb ϖ hϖ u hε v hv,
    leading_B_sq F T m N s hN hs b hb ϖ hϖ u hε hN']
  have h := (projective F T m N s hN hs ((ϖ:T)^b) H).2.2.2.1 y
  have hn : boundaryQuartic S₀ B₀ ≠ 0 := (integralBoundaryQuartic_monic S₀ B₀).ne_zero
  rw [mem_rootSet_of_ne hn] at h
  simpa [boundaryQuartic, mul_pow, hε] using h

private theorem square_of_coordinate {k : Type} [Field k] (C B y c : k)
    (hB : B ≠ 0) (hc : c ≠ 0) (hy : y^4 - C * y^3 + B^2 = 0)
    (he : y = C + c^2) : y ≠ 0 ∧ IsSquare (-y) := by
  have hy₀ : y ≠ 0 := by
    intro hz
    exact pow_ne_zero 2 hB (by simpa [hz] using hy)
  refine ⟨hy₀, (isSquare_iff_exists_sq _).mpr ⟨B / (c*y), ?_⟩⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero hc hy₀))]
  linear_combination -hy + y^3 * he

include hN hs hb hε in
theorem primed_root_square (v : ringOfIntegers T) (hv : (v:T) = s₁ * (ϖ:T)^(2*b))
    (y : ResidueField T) (hy : y^4 - residueMap T v * y^3 + B₁^2 = 0) :
    y ≠ 0 ∧ IsSquare (-y) := by
  obtain ⟨x, hx⟩ := (primed_correspondence F T m N s hN hs b hb ϖ hϖ u hε hN' v hv y).mp hy
  have he : ε ≠ 0 := fun h => by simp [h] at hε
  have hB : B₁ ≠ 0 := by
    rw [leading_B F T m N s hN hs b hb ϖ hϖ u hε hN']
    exact mul_ne_zero he (scaledB_ne_zero F T m N s hN hs ((ϖ:T)^b) H)
  exact square_of_coordinate _ _ _ _ hB
    (mul_ne_zero he (digit_ne_zero F T m N s hN hs ((ϖ:T)^b) H x)) hy hx

include hN hs hb hε in
/-- Existence of primed boundary data including the square criterion
and splitting of the entire residue quartic. -/
theorem exists_primed_root :
    ∃ (v : ringOfIntegers T) (y : ResidueField T),
      (v:T) = s₁ * (ϖ:T)^(2*b) ∧
      y^4 - residueMap T v * y^3 + B₁^2 = 0 ∧ y ≠ 0 ∧ IsSquare (-y) ∧
      (boundaryQuartic (residueMap T v) B₁).Splits := by
  have hs' : ∃ v : ringOfIntegers T, (v:T) = s₁ * (ϖ:T)^(2*b) := by
    rcases s_order F T m s hs b hb u hε with hs' | hs'
    · exact ⟨0, by rw [hs', zero_mul, Subring.coe_zero]⟩
    · exact ⟨leadingUnit T ϖ hϖ (2*b) s₁ hs', rfl⟩
  obtain ⟨v,hv⟩ := hs'
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card R by rw [root_card F T m N s hN hs]; decide)
  let y := residueMap T v + (ε * D x)^2
  have hy := (primed_correspondence F T m N s hN hs b hb ϖ hϖ u hε hN' v hv y).mpr ⟨x,rfl⟩
  obtain ⟨hy₀,hsq⟩ := primed_root_square F T m N s hN hs b hb ϖ hϖ u hε hN' v hv y hy
  exact ⟨v, y, hv, hy, hy₀, hsq, primed_splits F T m N s hN hs b hb ϖ hϖ u hε hN' v hv⟩

end GL3LLC.BoundaryPrimedQuartic
