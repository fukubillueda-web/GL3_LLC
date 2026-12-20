import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Norm.Defs

/-!
# Trace and norm under an isomorphism of field extensions

Transport a basis across the commuting square. The resulting matrices
of multiplication agree entrywise under the base field isomorphism,
so both conclusions hold for inseparable extensions as well.
-/

namespace GL3LLC.FieldSquare

noncomputable section

variable {K F D E : Type} [Field K] [Field F] [Field D] [Field E]
    [Algebra K D] [Algebra F E]
    (e : K ≃+* F) (f : D ≃+* E)
    (h : ∀ x, f (algebraMap K D x) = algebraMap F E (e x))

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The top horizontal arrow is semilinear over the bottom one. -/
def semilinear : D ≃ₛₗ[(e : K →+* F)] E where
  toEquiv := f.toEquiv
  map_add' := f.map_add
  map_smul' a x := by
    change f (a • x) = e a • f x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, h]

variable {ι : Type}

/-- Transporting a basis by the square of field isomorphisms. -/
def basis (b : Module.Basis ι K D) : Module.Basis ι F E :=
  Module.Basis.ofRepr (((semilinear e f h).symm.trans b.repr).trans
    (Finsupp.mapRange.linearEquiv e.toSemilinearEquiv))

theorem basis_repr (b : Module.Basis ι K D) (x : D) (i : ι) :
    (basis e f h b).repr (f x) i = e (b.repr x i) := by
  change e (b.repr (f.symm (f x)) i) = _
  rw [f.symm_apply_apply]

theorem basis_apply (b : Module.Basis ι K D) (i : ι) :
    basis e f h b i = f (b i) := by
  classical
  apply (basis e f h b).ext_elem
  intro j
  rw [basis_repr, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simp

/-- Each entry of the multiplication matrix transforms by the base field map. -/
theorem leftMulMatrix_map [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K D) (x : D) :
    (Algebra.leftMulMatrix b x).map e = Algebra.leftMulMatrix (basis e f h b) (f x) := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    basis_apply, ← map_mul, basis_repr]

variable [Module.Finite K D]

include h in
theorem finrank_map : Module.finrank K D = Module.finrank F E := by
  rw [Module.finrank_eq_card_basis (basis e f h (Module.finBasis K D)), Fintype.card_fin]

include h in
/-- Field trace is natural under a commutative square of field isomorphisms. -/
theorem trace_map (x : D) :
    e (Algebra.trace K D x) = Algebra.trace F E (f x) := by
  let b := Module.finBasis K D
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (basis e f h b),
    AddMonoidHom.map_trace, leftMulMatrix_map e f h]

include h in
/-- Field norm is natural under a commutative square of field isomorphisms. -/
theorem norm_map (x : D) :
    e (Algebra.norm K x) = Algebra.norm F (f x) := by
  let b := Module.finBasis K D
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det (basis e f h b),
    RingEquiv.map_det, RingEquiv.mapMatrix_apply, leftMulMatrix_map e f h]

end

end GL3LLC.FieldSquare
