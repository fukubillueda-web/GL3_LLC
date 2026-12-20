import GL3LLC.Section17IwahoriPowers
import GL3LLC.CubicDifferent
import Mathlib.RingTheory.Trace.Defs

/-!
# The uniformizer basis adapted to the cubic Iwahori filtration

Take the reverse power basis of a totally ramified cubic extension.
Nonzero terms in the basis expansion have distinct orders modulo three,
so the lattice chain is read off from the three coefficients. The matrix
of multiplication then realizes the field filtration exactly inside the
standard Iwahori layers. No separability hypothesis is needed.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicIwahoriBasis

open Section17IwahoriPowers

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]

private def powerBasis (hres : residueDegree F E = 1) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) : PowerBasis F E :=
  PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (pi : E))
    (CubicDifferent.field_adjoin_eq_top_of_integer_adjoin_eq_top F E pi
      (algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one F E hres pi hpi))

variable (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- The ordered basis `π², π, 1` puts the integral order in upper Iwahori form. -/
def basis : Module.Basis (Fin 3) F E :=
  let pb := powerBasis F E hres pi hpi
  let e := finCongr (pb.finrank.symm.trans hdeg)
  pb.basis.reindex (e.trans Fin.revPerm)

theorem basis_apply (i : Fin 3) :
    basis F E hdeg hres pi hpi i = (pi : E) ^ (2 - i.val) := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp only [Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev]
  rw [show 3 - (i.val + 1) = 2 - i.val by omega]
  rfl

theorem ord_basis (i : Fin 3) :
    ord E (basis F E hdeg hres pi hpi i) = ((2 - (i.val : ℤ) : ℤ) : WithTop ℤ) := by
  rw [basis_apply, ord_pow, ord_uniformizer E hpi, ← WithTop.coe_one, ← WithTop.coe_nsmul,
    nsmul_eq_mul, mul_one]
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by omega)

/-- The regular representation in the adapted basis. -/
def emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  Algebra.leftMulMatrix (basis F E hdeg hres pi hpi)

theorem emb_apply (x : E) (i j : Fin 3) :
    emb F E hdeg hres pi hpi x i j =
      (basis F E hdeg hres pi hpi).repr (x * basis F E hdeg hres pi hpi j) i :=
  Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem trace_emb (x : E) :
    (emb F E hdeg hres pi hpi x).trace = Algebra.trace F E x :=
  (Algebra.trace_eq_matrix_trace (basis F E hdeg hres pi hpi) x).symm

theorem det_emb (x : E) :
    (emb F E hdeg hres pi hpi x).det = Algebra.norm F x :=
  (Algebra.norm_eq_matrix_det (basis F E hdeg hres pi hpi) x).symm

private theorem ord_smul_basis (a : F) (i : Fin 3) {m : ℤ} (hm : ord F a = (m : WithTop ℤ)) :
    ord E (a • basis F E hdeg hres pi hpi i) =
      ((3 * m + (2 - (i.val : ℤ)) : ℤ) : WithTop ℤ) := by
  have hram := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg, hres, mul_one] at hram
  rw [Algebra.smul_def, ord_mul, ord_algebraMap, ← hram, hm, ord_basis, ← WithTop.coe_nsmul,
    nsmul_eq_mul, ← WithTop.coe_add]
  norm_num

private theorem smul_basis_mem_iff (a : F) (i : Fin 3) (r : ℤ) :
    a • basis F E hdeg hres pi hpi i ∈ lattice E r ↔
      a ∈ lattice F ((r + (i.val : ℤ)) / 3) := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr ha)
  rw [mem_lattice, mem_lattice, ord_smul_basis F E hdeg hres pi hpi a i hm.symm, ← hm,
    WithTop.coe_le_coe, WithTop.coe_le_coe]
  omega

private theorem ord_add_min (x y : E) (h : ord E x = ord E y → ord E y = ⊤) :
    ord E (x + y) = min (ord E x) (ord E y) := by
  by_cases he : ord E x = ord E y
  · have hy := (ord_eq_top_iff E).mp (h he)
    simp [hy]
  · exact ord_add_eq_min E he

/-- Distinct basis terms can have the same order only if both vanish. -/
private theorem no_cancellation (a b : F) {i j : Fin 3} (hij : i ≠ j)
    (he : ord E (a • basis F E hdeg hres pi hpi i) =
      ord E (b • basis F E hdeg hres pi hpi j)) :
    ord E (b • basis F E hdeg hres pi hpi j) = ⊤ := by
  by_cases ha : a = 0
  · rw [← he, ha, zero_smul, ord_zero]
  by_cases hb : b = 0
  · rw [hb, zero_smul, ord_zero]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr ha)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hb)
  rw [ord_smul_basis F E hdeg hres pi hpi a i hm.symm,
    ord_smul_basis F E hdeg hres pi hpi b j hn.symm, WithTop.coe_eq_coe] at he
  exact (hij (Fin.ext (by omega))).elim

/-- The lattice condition in the reversed power basis, for any integer level. -/
theorem mem_lattice_iff (r : ℤ) (x : E) :
    x ∈ lattice E r ↔ ∀ i : Fin 3,
      (basis F E hdeg hres pi hpi).repr x i ∈ lattice F ((r + (i.val : ℤ)) / 3) := by
  let b := basis F E hdeg hres pi hpi
  let f (i : Fin 3) := b.repr x i • b i
  have hadd : f 0 + f 1 + f 2 = x := (Fin.sum_univ_three f).symm.trans (b.sum_repr x)
  have hdisj (i j : Fin 3) (hij : i ≠ j) : ord E (f i) = ord E (f j) → ord E (f j) = ⊤ :=
    no_cancellation F E hdeg hres pi hpi _ _ hij
  have h01 := ord_add_min E _ _ (hdisj 0 1 (by decide))
  have h012 : ord E (f 0 + f 1) = ord E (f 2) → ord E (f 2) = ⊤ := by
    rw [h01]
    rcases min_choice (ord E (f 0)) (ord E (f 1)) with h | h
    · rw [h]
      exact hdisj 0 2 (by decide)
    · rw [h]
      exact hdisj 1 2 (by decide)
  have hmin := ord_add_min E _ _ h012
  rw [hadd, h01] at hmin
  have hterm (i : Fin 3) : (r : WithTop ℤ) ≤ ord E (f i) ↔
      b.repr x i ∈ lattice F ((r + (i.val : ℤ)) / 3) :=
    (mem_lattice E).symm.trans (smul_basis_mem_iff F E hdeg hres pi hpi _ i r)
  rw [mem_lattice, hmin, le_min_iff, le_min_iff, hterm, hterm, hterm]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2⟩

/-- An element has field order at least `r` precisely when its multiplication
matrix belongs to the `r`th standard Iwahori layer. -/
theorem emb_mem_iff (r : ℤ) (x : E) :
    InIwahoriPower F r (emb F E hdeg hres pi hpi x) ↔ x ∈ lattice E r := by
  constructor
  · intro h
    apply (mem_lattice_iff F E hdeg hres pi hpi r x).mpr
    intro i
    simpa [emb_apply, basis_apply, entryDepth] using h i 2
  · intro hx i j
    have hj : basis F E hdeg hres pi hpi j ∈ lattice E (2 - (j.val : ℤ)) := by
      rw [mem_lattice, ord_basis]
    have hc := (mem_lattice_iff F E hdeg hres pi hpi _ _).mp (mul_mem_lattice E hx hj) i
    rw [emb_apply, show entryDepth r i j = (r + (2 - (j.val : ℤ)) + i.val) / 3 by
      unfold entryDepth
      omega]
    exact hc

end
end GL3LLC.CubicIwahoriBasis
