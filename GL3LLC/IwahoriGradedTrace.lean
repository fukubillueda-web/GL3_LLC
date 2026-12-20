import GL3LLC.CubicIwahoriBasis
import GL3LLC.IwahoriUnits
import GL3LLC.CubicWeilComparison
import GL3LLC.IwahoriDigits

/-!
# Quadratic trace on the graded Iwahori layer

Moving a diagonal matrix across a matrix of depth `h` rotates its entries
modulo the next layer. When three does not divide `h`, the trace of the
rotated diagonal times the original diagonal contains all three mixed
products. This gives the quadratic phase of the even core case in
`thm:general-automorphic-factors`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriGradedTrace

open Section17IwahoriPowers CubicIwahoriBasis CubicResidueData CubicTwistResidue
open IwahoriDigits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A column `j` in the graded layer has its only possible contribution
in row `j - h` modulo three. -/
def rotate (h : ℕ) (j : Fin 3) : Fin 3 :=
  ⟨(j.val + 3 - h % 3) % 3, by omega⟩

theorem move_diag (h : ℕ) (x : Fin 3 → ResidueField F)
    {A : Matrix (Fin 3) (Fin 3) F} (hA : InIwahoriPower F (h : ℤ) A) :
    InIwahoriPower F ((h : ℤ) + 1)
      (diag F x * A - A * diag F (x ∘ rotate h)) := by
  intro i j
  by_cases hij : rotate h j = i
  · simp only [Matrix.sub_apply, diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Function.comp_apply, hij, mul_comm (A i j), sub_self]
    exact zero_mem _
  · have hdepth : entryDepth ((h : ℤ) + 1) i j = entryDepth (h : ℤ) i j := by
      have hne : (j.val + 3 - h % 3) % 3 ≠ i.val := fun he => hij (Fin.ext he)
      unfold entryDepth
      omega
    have hl := IwahoriTraceDual.mul_mem F (diag_mem F x) hA
    have hr := IwahoriTraceDual.mul_mem F hA (diag_mem F (x ∘ rotate h))
    rw [zero_add] at hl
    rw [add_zero] at hr
    rw [hdepth]
    exact IwahoriUnits.sub_mem F hl hr i j

/-- The integral lift of the three mixed products. -/
noncomputable def mixed (x : Fin 3 → ResidueField F) : ringOfIntegers F :=
  teichmuller F (x 0) * teichmuller F (x 1) +
    teichmuller F (x 1) * teichmuller F (x 2) +
      teichmuller F (x 2) * teichmuller F (x 0)

theorem trace_diag (h : ℕ) (hnd : ¬ 3 ∣ h) (x : Fin 3 → ResidueField F) :
    (diag F (x ∘ rotate h) * diag F x).trace = (mixed F x : F) := by
  simp only [diag, Matrix.diagonal_mul_diagonal, Matrix.trace_fin_three,
    Matrix.diagonal_apply_eq, Function.comp_apply, mixed, Subring.coe_add, Subring.coe_mul]
  have hmod : h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hmod with hmod | hmod
  · rw [show rotate h 0 = 2 by simp [rotate, hmod],
      show rotate h 1 = 0 by simp [rotate, hmod],
      show rotate h 2 = 1 by simp [rotate, hmod]]
    ring
  · rw [show rotate h 0 = 1 by simp [rotate, hmod],
      show rotate h 1 = 2 by simp [rotate, hmod],
      show rotate h 2 = 0 by simp [rotate, hmod]]
    ring

/-- The quadratic matrix differs from the rotated diagonal product
times its leading scalar by an element of the radical. -/
theorem square_error (h : ℕ) (x : Fin 3 → ResidueField F)
    {A B C : Matrix (Fin 3) (Fin 3) F}
    (hA : InIwahoriPower F (h : ℤ) A)
    (hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B)
    (hC : InIwahoriPower F 1 (B * A ^ 2 - C)) :
    InIwahoriPower F 1
      (B * (A * diag F x) ^ 2 - C * (diag F (x ∘ rotate h) * diag F x)) := by
  have he1 := IwahoriTraceDual.mul_mem F
    (IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hB hA) (move_diag F h x hA))
    (diag_mem F x)
  have he2 := IwahoriTraceDual.mul_mem F hC
    (IwahoriTraceDual.mul_mem F (diag_mem F (x ∘ rotate h)) (diag_mem F x))
  rw [show -((2 * h : ℕ) : ℤ) + h + ((h : ℤ) + 1) + 0 = 1 by omega] at he1
  rw [zero_add, add_zero] at he2
  simpa only [pow_two, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel] using
    IwahoriUnits.add_mem F he1 he2

/-- Reduction after dividing an integral argument by two. -/
theorem half_phase (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (hchar : residueCharacteristic F = 3) (z : F) (u : ringOfIntegers F)
    (hu : z - (u : F) ∈ lattice F 1) :
    (psi.character (z / 2) : ℂ) = basePsi F psi hpsi (residueMap F u / 2) := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2F : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  have h2k : (2 : ResidueField F) ≠ 0 := by
    apply Ring.two_ne_zero
    change residueCharacteristic F ≠ 2
    omega
  let v := teichmuller F (residueMap F u / 2)
  have huv : (u : F) - 2 * (v : F) ∈ lattice F 1 := by
    apply (residueMap_eq_residueMap_iff F u (2 * v)).mp
    rw [map_mul, map_ofNat, residueMap_teichmuller, mul_div_cancel₀ _ h2k]
  have hz : z / 2 - (v : F) ∈ lattice F 1 := by
    rw [show z / 2 - (v : F) = (z - 2 * (v : F)) / 2 by field_simp]
    apply (div_mem_lattice_iff F 2 _ 0 1 h2).mpr
    simpa only [sub_add_sub_cancel, zero_add] using add_mem_lattice F hu huv
  have htriv := (psi.trivialOnLattice_iff 1).mpr (by omega) _ hz
  have he := ContinuousAddChar.map_add_eq_mul psi.character (z / 2 - (v : F)) (v : F)
  rw [sub_add_cancel, htriv, one_mul] at he
  rw [he]
  exact basePsi_normalization F psi hpsi _

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- Multiplication by an integral field element induces its common residue
as a scalar on every successive quotient of the lattice chain. -/
theorem emb_sub_scalar (u : ringOfIntegers E) :
    let a := (commonResidue F E hdeg hres).symm (residueMap E u)
    InIwahoriPower F 1 (emb F E hdeg hres pi hpi (u : E) -
      algebraMap F (Matrix (Fin 3) (Fin 3) F) (teichmuller F a : F)) := by
  intro a
  let b := teichmuller F a
  have he : residueMap E u = extensionResidueMap F E (residueMap F b) := by
    rw [residueMap_teichmuller, ← commonResidue_apply F E hdeg hres]
    exact ((commonResidue F E hdeg hres).apply_symm_apply _).symm
  have hdiff : (u : E) - algebraMap F E (b : F) ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E u
      (algebraMap (ringOfIntegers F) (ringOfIntegers E) b)).mp
    exact he.trans (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) b)
  have hm := (emb_mem_iff F E hdeg hres pi hpi 1 _).mpr hdiff
  rwa [map_sub, AlgHom.commutes] at hm

/-- The trace congruence before applying the additive character. -/
theorem trace_congr (h : ℕ) (hnd : ¬ 3 ∣ h)
    (beta : E) (hbeta : ord E beta = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ))
    (x : Fin 3 → ResidueField F) :
    let A := emb F E hdeg hres pi hpi ((pi : E) ^ h)
    let X := A * diag F x
    let B := emb F E hdeg hres pi hpi beta
    let a := (commonResidue F E hdeg hres).symm
      (residueMap E (leadingUnit E pi hpi (2 * h) beta hbeta))
    (B * X ^ 2).trace - ((teichmuller F a * mixed F x : ringOfIntegers F) : F) ∈
      lattice F 1 := by
  intro A X B a
  have hA : InIwahoriPower F (h : ℤ) A := by
    apply (emb_mem_iff F E hdeg hres pi hpi _ _).mpr
    rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
    simp
  have hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) B :=
    (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hbeta.ge)
  let C := algebraMap F (Matrix (Fin 3) (Fin 3) F) (teichmuller F a : F)
  have hC : InIwahoriPower F 1 (B * A ^ 2 - C) := by
    have he := emb_sub_scalar F E hdeg hres pi hpi (leadingUnit E pi hpi (2 * h) beta hbeta)
    change InIwahoriPower F 1
      (emb F E hdeg hres pi hpi (beta * (pi : E) ^ (2 * h)) - C) at he
    rw [Nat.mul_comm 2 h, pow_mul, map_mul, map_pow] at he
    exact he
  have he := IwahoriTraceDual.trace_mem F (square_error F h x hA hB hC)
  rw [Matrix.trace_sub] at he
  unfold C at he
  rw [← Algebra.smul_def, Matrix.trace_smul, trace_diag F h hnd, smul_eq_mul] at he
  exact he

/-- The actual quadratic phase of the even-depth core sum. -/
theorem phase (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (hchar : residueCharacteristic F = 3) (h : ℕ) (_hh : 0 < h) (hnd : ¬ 3 ∣ h)
    (beta : E) (hbeta : ord E beta = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ))
    (x : Fin 3 → ResidueField F) :
    let A := emb F E hdeg hres pi hpi ((pi : E) ^ h)
    let X := A * diag F x
    let B := emb F E hdeg hres pi hpi beta
    let a := (commonResidue F E hdeg hres).symm
      (residueMap E (leadingUnit E pi hpi (2 * h) beta hbeta))
    (psi.character ((B * X ^ 2).trace / 2) : ℂ) =
      basePsi F psi hpsi ((a / 2) * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0)) := by
  intro A X B a
  have he := trace_congr F E hdeg hres pi hpi h hnd beta hbeta x
  rw [half_phase F psi hpsi hchar _ (teichmuller F a * mixed F x) he]
  simp only [mixed, map_mul, map_add, residueMap_teichmuller]
  congr 1
  ring

end GL3LLC.IwahoriGradedTrace
