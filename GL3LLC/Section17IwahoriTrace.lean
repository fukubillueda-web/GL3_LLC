import GL3LLC.Section17DeterminantDepth
import LanglandsFirstMainLemma.Basic.CharacterConductors

/-!
# The Iwahori radical trace calculation

Concrete entry conditions define the standard integral Iwahori order and its
radical. Their trace pairing takes values in the maximal ideal. This proves
the scalar-approximation equality in `lem:automorphic-conductor-lowering`
from actual matrix radical membership.
-/

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.Section17IwahoriTrace

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The standard Iwahori order: integral entries, with entries strictly below
the diagonal in the maximal ideal. -/
def IsIntegralIwahori (Y : Matrix (Fin 3) (Fin 3) F) : Prop :=
  (∀ i j, Y i j ∈ lattice F 0) ∧
    (∀ i j, j < i → Y i j ∈ lattice F 1)

/-- Its radical: integral entries, with diagonal and lower entries in the
maximal ideal. -/
def IsIwahoriRadical (B : Matrix (Fin 3) (Fin 3) F) : Prop :=
  (∀ i j, B i j ∈ lattice F 0) ∧
    (∀ i j, j ≤ i → B i j ∈ lattice F 1)

/-- In every term `B i j * Y j i` of the trace pairing, one factor is in the
maximal ideal and the other is integral. -/
theorem radical_mul_iwahori_trace_mem
    {B Y : Matrix (Fin 3) (Fin 3) F}
    (hB : IsIwahoriRadical F B) (hY : IsIntegralIwahori F Y) :
    Matrix.trace (B * Y) ∈ lattice F 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply sum_mem_lattice F
  intro i _
  apply sum_mem_lattice F
  intro j _
  by_cases hji : j ≤ i
  · simpa using mul_mem_lattice F (hB.2 i j hji) (hY.1 j i)
  · have hij : i < j := lt_of_not_ge hji
    simpa using mul_mem_lattice F (hB.1 i j) (hY.2 j i hij)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Moving a scalar between factors expresses the parameter error as the
trace of the scaled error matrix times the integral Iwahori matrix. -/
theorem scalar_trace_decomposition
    (c b : F) (beta Y : Matrix (Fin 3) (Fin 3) F) :
    Matrix.trace (beta * (c • Y)) =
      b * Matrix.trace (c • Y) +
        Matrix.trace ((c • (beta - b • 1)) * Y) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, sub_mul, one_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  ring

/-- The character sees only the scalar parameter when the scaled parameter
error is radical. Only triviality on the maximal ideal is needed here. -/
theorem character_scalar_approximation_of_trivial
    (psi : ContinuousAddChar F) (hpsi : AddCharTrivialOnLattice F psi 1)
    (c b : F) (beta Y : Matrix (Fin 3) (Fin 3) F)
    (hY : IsIntegralIwahori F Y)
    (hbeta : IsIwahoriRadical F (c • (beta - b • 1))) :
    psi (Matrix.trace (beta * (c • Y))) =
      psi (b * Matrix.trace (c • Y)) := by
  have herr : psi (Matrix.trace ((c • (beta - b • 1)) * Y)) = 1 :=
    hpsi _ (radical_mul_iwahori_trace_mem F hbeta hY)
  rw [scalar_trace_decomposition F c b beta Y,
    ContinuousAddChar.map_add_eq_mul, herr, mul_one]

/-- The manuscript scalar approximation for `X = pi^a • Y`.
No order hypothesis on `pi` or `b`, and no positivity hypothesis on `a`,
is necessary once the displayed radical-membership condition is known. -/
theorem character_scalar_approximation
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (a : ℕ) (pi b : F) (beta Y : Matrix (Fin 3) (Fin 3) F)
    (hY : IsIntegralIwahori F Y)
    (hbeta : IsIwahoriRadical F (pi ^ a • (beta - b • 1))) :
    let X := pi ^ a • Y
    psi (Matrix.trace (beta * X)) = psi (b * Matrix.trace X) := by
  exact character_scalar_approximation_of_trivial F psi
    (by simpa using hpsi.trivial) (pi ^ a) b beta Y hY hbeta

/-- Scaling an actual Iwahori matrix by a uniformizer power supplies the
entry-depth hypothesis of the proved determinant calculation. -/
theorem uniformizer_pow_smul_hasEntryDepth
    (a : ℕ) (pi : F) (hpi : ord F pi = 1)
    {Y : Matrix (Fin 3) (Fin 3) F} (hY : IsIntegralIwahori F Y) :
    Section17DeterminantDepth.HasEntryDepth F (a : ℤ) (pi ^ a • Y) := by
  have hpow : pi ^ a ∈ lattice F (a : ℤ) := by
    rw [mem_lattice, ord_pow, hpi]
    simp
  intro i j
  change pi ^ a * Y i j ∈ lattice F (a : ℤ)
  simpa using mul_mem_lattice F hpow (hY.1 i j)

end GL3LLC.Section17IwahoriTrace

#print axioms GL3LLC.Section17IwahoriTrace.radical_mul_iwahori_trace_mem
#print axioms GL3LLC.Section17IwahoriTrace.character_scalar_approximation
#print axioms GL3LLC.Section17IwahoriTrace.uniformizer_pow_smul_hasEntryDepth
