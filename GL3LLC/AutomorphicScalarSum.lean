import GL3LLC.IwahoriCosets
import GL3LLC.AutomorphicGaussian
import GL3LLC.CubicWeilComparison

/-!
# Scalar stationary sum on the full graded diagonal

In the high even branch of thm:general-automorphic-factors, the diagonal
entries of a representative give three principal units. The quadratic
linearizer cancels the linear part of each phase, leaving three independent
copies of the normalized rank-one stationary sum.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.AutomorphicScalarSum

open Matrix.GeneralLinearGroup IwahoriDigits StationaryGaussianFactor

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (rho : ringOfIntegers F)

noncomputable def A (a : ℕ) : Matrix (Fin 3) (Fin 3) F :=
  (rho : F) ^ a • (1 : Matrix (Fin 3) (Fin 3) F)

noncomputable def B (a : ℕ) : Matrix (Fin 3) (Fin 3) F :=
  ((rho : F) ^ a)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) F)

variable (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F)) (a : ℕ)

include hrho in
theorem A_mem : InIwahoriPower F (3 * (a : ℤ)) (A F rho a) := by
  simpa only [zero_add, A] using uniformizer_pow_smul_mem F (IwahoriUnits.one_mem_order F)
    a (rho : F) (ord_uniformizer F hrho)

include hrho in
theorem B_mem : InIwahoriPower F (-(3 * (a : ℤ))) (B F rho a) := by
  intro i j
  have h : ((rho : F) ^ a)⁻¹ ∈ lattice F (-(a : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer F hrho]
    simp
  have he : entryDepth (-(3 * (a : ℤ))) i j = -(a : ℤ) + entryDepth 0 i j := by
    simpa only [zero_add, mul_neg] using entryDepth_add_three_mul 0 (-(a : ℤ)) i j
  rw [he]
  exact mul_mem_lattice F h (IwahoriUnits.one_mem_order F i j)

include hrho in
theorem A_mul_B : A F rho a * B F rho a = 1 := by
  have hn : (rho : F) ≠ 0 := (ord_ne_top_iff F).mp (by rw [ord_uniformizer F hrho]; simp)
  rw [A, B, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ (pow_ne_zero a hn), one_smul]

include hrho in
theorem B_mul_A : B F rho a * A F rho a = 1 := by
  have hn : (rho : F) ≠ 0 := (ord_ne_top_iff F).mp (by rw [ord_uniformizer F hrho]; simp)
  rw [B, A, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero a hn), one_smul]

variable (ha : 0 < a)

/-- The representative for the triple of residue classes at depth 3a. -/
noncomputable def R (x : Fin 3 → ResidueField F) : Matrix.GeneralLinearGroup (Fin 3) F :=
  IwahoriCosets.rep F (3 * (a : ℤ)) (by omega) (A F rho a) (A_mem F rho hrho a) x

theorem R_val (x : Fin 3 → ResidueField F) :
    (R F rho hrho a ha x).val =
      1 + Matrix.diagonal (fun i => (rho : F) ^ a * (teichmuller F (x i) : F)) := by
  rw [R, IwahoriCosets.rep_val, A, smul_mul_assoc, one_mul, diag, ← Matrix.diagonal_smul]
  rfl

theorem R_mem (x : Fin 3 → ResidueField F) :
    R F rho hrho a ha x ∈ IwahoriUnits.U F (3 * (a : ℤ)) (by omega) :=
  IwahoriCosets.rep_mem F _ _ _ _ x

theorem exists_unique_R (g : Matrix.GeneralLinearGroup (Fin 3) F)
    (hg : g ∈ IwahoriUnits.U F (3 * (a : ℤ)) (by omega)) :
    ∃! x, (R F rho hrho a ha x)⁻¹ * g ∈ IwahoriUnits.U F (3 * (a : ℤ) + 1) (by omega) :=
  IwahoriCosets.exists_unique_rep F _ _ _ (A_mem F rho hrho a) (B_mem F rho hrho a)
    (A_mul_B F rho hrho a) (B_mul_A F rho hrho a) g hg

theorem R_inv_mul_R_mem_iff (x y : Fin 3 → ResidueField F) :
    (R F rho hrho a ha x)⁻¹ * R F rho hrho a ha y ∈
      IwahoriUnits.U F (3 * (a : ℤ) + 1) (by omega) ↔ x = y :=
  IwahoriCosets.rep_inv_mul_rep_mem_iff F _ _ _ (A_mem F rho hrho a) (B_mem F rho hrho a)
    (A_mul_B F rho hrho a) (B_mul_A F rho hrho a) x y

variable (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : F)

/-- Evaluate the determinant character separately on each diagonal entry. -/
theorem diagonal_phase (hlin : CubicWeil.Linearizes F psi nu c)
    (hd : nu.conductor - 1 = 2 * a) (x : Fin 3 → ResidueField F) :
    (nu.character (det (R F rho hrho a ha x)) : ℂ)⁻¹ *
      (psi.character (c * ((R F rho hrho a ha x).val - 1).trace) : ℂ) =
    ∏ i, (psi.character (c * (rho : F) ^ (nu.conductor - 1) *
      (teichmuller F (x i) : F) ^ 2 / 2) : ℂ) := by
  let y (i : Fin 3) := (rho : F) ^ a * (teichmuller F (x i) : F)
  let D := det (R F rho hrho a ha x)
  have hdet : (D : F) = ∏ i, (1 + y i) := by
    change (R F rho hrho a ha x).val.det = _
    rw [R_val, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
  have hn : ∏ i, (1 + y i) ≠ 0 := hdet ▸ D.ne_zero
  let u (i : Fin 3) := Units.mk0 (1 + y i) (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))
  have hu : det (R F rho hrho a ha x) = ∏ i, u i := by
    apply Units.ext
    rw [Units.coe_prod]
    exact hdet
  have hy (i : Fin 3) : y i ∈ lattice F (a : ℤ) := by
    have hp : (rho : F) ^ a ∈ lattice F (a : ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer F hrho]
      simp
    simpa only [add_zero] using mul_mem_lattice F hp
      ((mem_lattice_zero_iff F).mpr (teichmuller F (x i)).property)
  have hν (i : Fin 3) :
      nu.character (u i) = psi.character (c * (y i - (y i) ^ 2 / 2)) := by
    have hi : (u i : F) - 1 = y i := add_sub_cancel_left 1 (y i)
    rw [hlin.2.1, hi]
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hi]
    exact lattice_antitone F (by omega) (hy i)
  have ht : psi.character (c * ((R F rho hrho a ha x).val - 1).trace) =
      ∏ i, psi.character (c * y i) := by
    rw [R_val, add_sub_cancel_left, Matrix.trace_diagonal]
    change psi.character (c * (∑ i, y i)) = _
    rw [Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_add,
      ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul]
  rw [ht, hu, map_prod, Units.coe_prod, Units.coe_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν]
  have hphase : c * y i = c * (y i - (y i) ^ 2 / 2) +
      c * (rho : F) ^ (nu.conductor - 1) * (teichmuller F (x i) : F) ^ 2 / 2 := by
    rw [hd, mul_comm 2 a, pow_mul]
    unfold y
    ring
  rw [hphase, ContinuousAddChar.map_add_eq_mul, Units.val_mul,
    inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- The normalized sum at the high even level is the cube of the stationary
Gaussian for the same linearizer and uniformizer. -/
theorem normalized_sum (hpsi : psi.conductor = -1) (hchar : residueCharacteristic F = 3)
    (hlin : CubicWeil.Linearizes F psi nu c) (hd : nu.conductor - 1 = 2 * a) :
    letI := residueFieldFintype F
    (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ ^ 3 *
      (∑ x : Fin 3 → ResidueField F, (nu.character (det (R F rho hrho a ha x)) : ℂ)⁻¹ *
        (psi.character (c * ((R F rho hrho a ha x).val - 1).trace) : ℂ)) =
      stationaryGaussian F psi rho (nu.conductor - 1) c ^ 3 := by
  letI := residueFieldFintype F
  have hc : ord F c = ((-((nu.conductor - 1 : ℕ) : ℤ)) : WithTop ℤ) :=
    (hlin.1.resolve_left (fun h => by omega)).2
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have hnorm := StationaryGaussianNormalization.stationaryGaussian_eq_normalized_even
    F psi 0 (nu.conductor - 1) (Nat.zero_le _) (by rw [Nat.sub_zero, hd]; exact even_two_mul _)
    (by simpa using hpsi) (CubicDiscriminantCharacter.residue_char_ne_two F hchar)
    h2 c rho hc hrho
  simp only [Nat.sub_zero] at hnorm
  simp only [diagonal_phase F rho hrho a ha psi nu c hlin hd, hnorm]
  exact AutomorphicGaussian.normalized_diagonal (ResidueField F) (fun z =>
    (psi.character (c * (rho : F) ^ (nu.conductor - 1) * (teichmuller F z : F) ^ 2 / 2) : ℂ))

end GL3LLC.AutomorphicScalarSum
