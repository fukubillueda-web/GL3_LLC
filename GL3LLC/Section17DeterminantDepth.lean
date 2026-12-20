import LanglandsFirstMainLemma.LocalField.Lattices
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Actual matrix coefficients in automorphic conductor lowering

The determinant calculation in `lem:automorphic-conductor-lowering` is proved
for actual `3 × 3` matrices. The second coefficient is the sum of the three
principal `2 × 2` minors; the third coefficient is the determinant. No
determinant-expansion or coefficient-depth hypothesis is used.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Section17DeterminantDepth

section Algebra

variable {R : Type*} [CommRing R]

/-- The quadratic coefficient of `det (1 + t • X)`. -/
def secondCoefficient (X : Matrix (Fin 3) (Fin 3) R) : R :=
  (X 0 0 * X 1 1 - X 0 1 * X 1 0) +
  (X 0 0 * X 2 2 - X 0 2 * X 2 0) +
  (X 1 1 * X 2 2 - X 1 2 * X 2 1)

/-- The full degree-three determinant expansion over any commutative ring. -/
theorem det_one_add_smul (t : R) (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (1 + t • X) = 1 + t * Matrix.trace X +
      t ^ 2 * secondCoefficient X + t ^ 3 * Matrix.det X := by
  simp [Matrix.det_fin_three, Matrix.trace_fin_three, secondCoefficient,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The determinant expansion used in the conductor-lowering calculation. -/
theorem det_one_add (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (1 + X) =
      1 + Matrix.trace X + secondCoefficient X + Matrix.det X := by
  simpa using det_one_add_smul (1 : R) X

end Algebra

section Depth

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Entrywise membership in a fractional valuation lattice. -/
def HasEntryDepth (a : ℤ) (X : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ i j, X i j ∈ lattice F a

theorem trace_mem {a : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : HasEntryDepth F a X) : Matrix.trace X ∈ lattice F a := by
  rw [Matrix.trace_fin_three]
  exact add_mem_lattice F (add_mem_lattice F (hX 0 0) (hX 1 1)) (hX 2 2)

theorem secondCoefficient_mem {a : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : HasEntryDepth F a X) : secondCoefficient X ∈ lattice F (2 * a) := by
  have hmul (i j k l : Fin 3) : X i j * X k l ∈ lattice F (2 * a) := by
    simpa only [two_mul] using mul_mem_lattice F (hX i j) (hX k l)
  exact add_mem_lattice F
    (add_mem_lattice F
      (sub_mem_lattice F (hmul 0 0 1 1) (hmul 0 1 1 0))
      (sub_mem_lattice F (hmul 0 0 2 2) (hmul 0 2 2 0)))
    (sub_mem_lattice F (hmul 1 1 2 2) (hmul 1 2 2 1))

theorem det_mem {a : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hX : HasEntryDepth F a X) : Matrix.det X ∈ lattice F (3 * a) := by
  have hmul (i j k l m n : Fin 3) :
      X i j * X k l * X m n ∈ lattice F (3 * a) := by
    simpa only [show a + a + a = 3 * a by omega] using
      mul_mem_lattice F (mul_mem_lattice F (hX i j) (hX k l)) (hX m n)
  rw [Matrix.det_fin_three]
  exact sub_mem_lattice F
    (add_mem_lattice F
      (add_mem_lattice F
        (sub_mem_lattice F
          (sub_mem_lattice F (hmul 0 0 1 1 2 2) (hmul 0 0 1 2 2 1))
          (hmul 0 1 1 0 2 2))
        (hmul 0 1 1 2 2 0))
      (hmul 0 2 1 0 2 1))
    (hmul 0 2 1 1 2 0)

/-- Expansion and all three exact depth bounds, with only an entrywise depth
hypothesis on the actual matrix. The depth index may even be negative. -/
theorem determinant_expansion_and_depth {a : ℤ}
    {X : Matrix (Fin 3) (Fin 3) F} (hX : HasEntryDepth F a X) :
    Matrix.det (1 + X) =
        1 + Matrix.trace X + secondCoefficient X + Matrix.det X ∧
      Matrix.trace X ∈ lattice F a ∧
      secondCoefficient X ∈ lattice F (2 * a) ∧
      Matrix.det X ∈ lattice F (3 * a) :=
  ⟨det_one_add X, trace_mem F hX, secondCoefficient_mem F hX, det_mem F hX⟩

/-- Scalar multiples of integral matrices have the expected entrywise depth.
In particular this applies to every integral Iwahori-order matrix. -/
theorem uniformizer_pow_smul_hasEntryDepth
    (pi : F) (hpi : ord F pi = 1) (a : ℕ)
    (A : Matrix (Fin 3) (Fin 3) (ringOfIntegers F)) :
    HasEntryDepth F (a : ℤ) (pi ^ a • A.map (fun x => (x : F))) := by
  have hpow : pi ^ a ∈ lattice F (a : ℤ) := by
    rw [mem_lattice, ord_pow, hpi]
    simp
  intro i j
  change pi ^ a * (A i j : F) ∈ lattice F (a : ℤ)
  simpa using mul_mem_lattice F hpow ((mem_lattice_zero_iff F).2 (A i j).property)

/-- The determinant calculation for `pi^a` times any integral matrix. -/
theorem integral_matrix_expansion_and_depth
    (pi : F) (hpi : ord F pi = 1) (a : ℕ)
    (A : Matrix (Fin 3) (Fin 3) (ringOfIntegers F)) :
    let X := pi ^ a • A.map (fun x => (x : F))
    Matrix.det (1 + X) =
        1 + Matrix.trace X + secondCoefficient X + Matrix.det X ∧
      Matrix.trace X ∈ lattice F (a : ℤ) ∧
      secondCoefficient X ∈ lattice F (2 * (a : ℤ)) ∧
      Matrix.det X ∈ lattice F (3 * (a : ℤ)) :=
  determinant_expansion_and_depth F (uniformizer_pow_smul_hasEntryDepth F pi hpi a A)

/-- At positive depth, the quadratic and cubic errors lie one step deeper. -/
theorem nonlinear_error_mem_succ {a : ℤ} (ha : 1 ≤ a)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : HasEntryDepth F a X) :
    Matrix.det (1 + X) - 1 - Matrix.trace X ∈ lattice F (a + 1) := by
  rw [det_one_add]
  have heq : 1 + Matrix.trace X + secondCoefficient X + Matrix.det X - 1 -
      Matrix.trace X = secondCoefficient X + Matrix.det X := by ring
  rw [heq]
  exact add_mem_lattice F
    (lattice_antitone F (by omega) (secondCoefficient_mem F hX))
    (lattice_antitone F (by omega) (det_mem F hX))

end Depth

end GL3LLC.Section17DeterminantDepth

#print axioms GL3LLC.Section17DeterminantDepth.det_one_add_smul
#print axioms GL3LLC.Section17DeterminantDepth.determinant_expansion_and_depth
#print axioms GL3LLC.Section17DeterminantDepth.integral_matrix_expansion_and_depth
#print axioms GL3LLC.Section17DeterminantDepth.nonlinear_error_mem_succ
