import GL3LLC.ClassicalFroehlichQueyrut
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cubic-order characters over a quadratic extension

A nonzero trace-zero element is constructed by dimension. Cayley–Hamilton
in dimension two identifies its square with minus its field norm. A
character trivial on the base therefore takes a square root of one there;
if its cube is one, its value is one. The only external input in the local
constant conclusion is the separately cited Fröhlich–Queyrut theorem.
-/

namespace GL3LLC.QuadraticCubicCharacterDelta

open LanglandsFirstMainLemma

section Fields

variable (F T : Type*) [Field F] [Field T] [Algebra F T] [Module.Finite F T]

omit [Module.Finite F T] in
/-- A quadratic extension has a nonzero trace-zero element. -/
theorem exists_ne_zero_trace_zero (hdeg : Module.finrank F T = 2) :
    ∃ z : T, z ≠ 0 ∧ Algebra.trace F T z = 0 := by
  have hnotinj : ¬ Function.Injective (Algebra.trace F T) := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [hdeg] at hle
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnotinj
  exact ⟨x - y, sub_ne_zero.mpr hne, by simp [map_sub, hxy]⟩

/-- The square of a trace-zero element in a quadratic extension is the
base-field scalar given by minus its actual norm. -/
theorem sq_eq_neg_norm_of_trace_zero
    (hdeg : Module.finrank F T = 2) (z : T)
    (hz : Algebra.trace F T z = 0) :
    z ^ 2 = algebraMap F T (-Algebra.norm F z) := by
  classical
  let b : Module.Basis (Fin 2) F T := Module.finBasisOfFinrankEq F T hdeg
  let M := Algebra.leftMulMatrix b z
  have hch := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at hch
  have htr : Matrix.trace M = 0 := by
    rw [← Algebra.trace_eq_matrix_trace b]
    exact hz
  simp only [htr, Polynomial.C_0, zero_mul, sub_zero, map_add, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C] at hch
  apply Algebra.leftMulMatrix_injective b
  rw [map_pow, AlgHom.commutes, map_neg, Algebra.norm_eq_matrix_det b]
  exact eq_neg_of_add_eq_zero_left hch

/-- The trace-zero element and its square as an actual base-field unit. -/
theorem exists_trace_zero_unit_sq_base (hdeg : Module.finrank F T = 2) :
    ∃ z : Tˣ, ∃ b : Fˣ,
      Algebra.trace F T (z : T) = 0 ∧
        z ^ 2 = Units.map (algebraMap F T).toMonoidHom b := by
  obtain ⟨z, hz0, hz⟩ := exists_ne_zero_trace_zero F T hdeg
  have hn : -Algebra.norm F z ≠ 0 := by
    intro hn
    have hsquare := sq_eq_neg_norm_of_trace_zero F T hdeg z hz
    rw [hn, map_zero] at hsquare
    exact hz0 (sq_eq_zero_iff.mp hsquare)
  refine ⟨Units.mk0 z hz0, Units.mk0 (-Algebra.norm F z) hn, hz, ?_⟩
  apply Units.ext
  exact sq_eq_neg_norm_of_trace_zero F T hdeg z hz

end Fields

section LocalFields

variable (F T : Type*) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [Algebra.IsSeparable F T]

/-- The actual finite local constant of a cubic-order character trivial
on the base of a separable quadratic extension is one, for every
admissible denominator. No conductor or ramification parity is assumed. -/
theorem deltaFinite_eq_one_of_cube_eq_one
    (hdeg : Module.finrank F T = 2) (h2 : (2 : F) ≠ 0)
    (eta : LocalQuasiCharData T)
    (hcube : ∀ u : Tˣ, eta.character u ^ 3 = 1)
    (hbase : ∀ u : Fˣ,
      eta.character (Units.map (algebraMap F T).toMonoidHom u) = 1)
    (psiF : LocalAddCharData F) (psiT : LocalAddCharData T)
    (htrace : ∀ x : T, psiT.character x = psiF.character (Algebra.trace F T x))
    (Gamma : AdmissibleGamma T eta psiT) :
    deltaFinite eta psiT Gamma = 1 := by
  obtain ⟨z, b, hz, hsq⟩ := exists_trace_zero_unit_sq_base F T hdeg
  have hsquare : eta.character z ^ 2 = 1 := by
    rw [← map_pow, hsq, hbase]
  have hvalue : eta.character z = 1 := by
    have hthree := hcube z
    rw [pow_succ, hsquare, one_mul] at hthree
    exact hthree
  rw [ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero F T
    hdeg h2 eta ⟨3, by norm_num, hcube⟩ hbase psiF psiT htrace z hz Gamma, hvalue]
  rfl

end LocalFields

end GL3LLC.QuadraticCubicCharacterDelta
