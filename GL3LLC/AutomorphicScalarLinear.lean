import GL3LLC.AutomorphicScalarSum

/-!
# The high even scalar sum from an ordinary linearizer

The three diagonal factors are exactly the three Hasse values in the
product of rank-one sums. Lamprecht's formula and the exact Hasse norm
give the cube identity without a quadratic linearization hypothesis.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicScalarSum

open Matrix.GeneralLinearGroup

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (rho : ringOfIntegers F)
  (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F)) (a : ℕ) (ha : 0 < a)
  (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : Fˣ)

/-- Split the diagonal phase using any units with the prescribed entries. -/
private theorem diagonal_linear (x : Fin 3 → ResidueField F) (u : Fin 3 → Fˣ)
    (hu : ∀ i, (u i : F) = 1 + (rho : F) ^ a * (teichmuller F (x i) : F)) :
    (nu.character (det (R F rho hrho a ha x)) : ℂ)⁻¹ *
      (psi.character ((c : F) * ((R F rho hrho a ha x).val - 1).trace) : ℂ) =
    ∏ i, (psi.character ((c : F) * ((rho : F) ^ a * (teichmuller F (x i) : F))) : ℂ) *
      (nu.character (u i) : ℂ)⁻¹ := by
  have hdet : det (R F rho hrho a ha x) = ∏ i, u i := by
    apply Units.ext
    rw [Units.coe_prod]
    change (R F rho hrho a ha x).val.det = _
    rw [R_val, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
    exact Finset.prod_congr rfl fun i _ => (hu i).symm
  rw [hdet, map_prod, Units.coe_prod, R_val, add_sub_cancel_left, Matrix.trace_diagonal,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  rw [Fin.sum_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, mul_add, mul_add,
    ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul,
    Units.val_mul, Units.val_mul]

/-- The scalar identity of thm:general-automorphic-factors in even depth,
for every admissible denominator and ordinary linearizer. -/
theorem linear_cube (hpsi : psi.conductor = -1) (hd : nu.conductor - 1 = 2 * a)
    (hc : ord F (c : F) = ((-((nu.conductor - 1 : ℕ) : ℤ)) : WithTop ℤ))
    (hlin : ∀ u : Fˣ, u ∈ unitFiltration F ((nu.conductor - 1) / 2 + 1) →
      nu.character u = psi.character ((c : F) * ((u : F) - 1)))
    (Gamma : AdmissibleGamma F nu psi) :
    letI := residueFieldFintype F
    (nu.character c : ℂ)⁻¹ ^ 3 * (psi.character (c : F) : ℂ) ^ 3 *
      ((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ ^ 3 *
        (∑ x : Fin 3 → ResidueField F,
          (nu.character (det (R F rho hrho a ha x)) : ℂ)⁻¹ *
            (psi.character ((c : F) * ((R F rho hrho a ha x).val - 1).trace) : ℂ))) =
      deltaFinite nu psi Gamma ^ 3 := by
  letI := residueFieldFintype F
  have hm : nu.conductor = 2 * a + 1 := by omega
  have hl : 1 < nu.conductor := by omega
  have hdepth : (nu.conductor - 1) / 2 + 1 = a + 1 := by omega
  rw [hdepth] at hlin
  let hr := lamprechtFormula_stationaryDepth F nu a 1 (by omega) hm hl
  have hb : ord F (((Gamma : Fˣ) : F) * (c : F)) = 0 := by
    rw [ord_mul, Gamma.property, hc, hpsi]
    norm_cast
    omega
  let b : lattice F ((nu.conductor : ℤ) - (nu.conductor : ℤ)) :=
    ⟨((Gamma : Fˣ) : F) * (c : F), by rw [mem_lattice, hb, sub_self]; simp⟩
  have hclass : latticeQuotientMk F (sub_le_sub_left hr.int_le_conductor (nu.conductor : ℤ)) b =
      stationaryNumeratorClass F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property := by
    apply (latticeQuotientMk_eq_stationaryNumeratorClass_iff
      F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property b).mpr
    intro x
    have hu := hlin (positiveUnitOfLattice F hr.pos x) (positiveUnitOfLattice F hr.pos x).property
    have harg : (b : F) * (x : F) / ((Gamma : Fˣ) : F) = (c : F) * (x : F) := by
      dsimp [b]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [harg]
    simpa only [coe_positiveUnitOfLattice, add_sub_cancel_left] using hu
  have hrep : lamprechtStationaryRepresentativeUnit F nu psi hr Gamma b hclass =
      (Gamma : Fˣ) * c := by
    apply Units.ext
    rfl
  have hfactor : (nu.character (Gamma : Fˣ) : ℂ) *
      lamprechtElementaryFactor F nu psi Gamma ((Gamma : Fˣ) * c) =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) := by
    rw [lamprechtElementaryFactor]
    have harg : ((((Gamma : Fˣ) * c : Fˣ) : F) / ((Gamma : Fˣ) : F)) = (c : F) := by simp
    rw [harg]
    simp only [map_mul, Units.val_mul]
    field_simp [Units.ne_zero (nu.character (Gamma : Fˣ)), Units.ne_zero (nu.character c)]
  have hn : (rho : F) ≠ 0 := (ord_ne_top_iff F).mp (by rw [ord_uniformizer F hrho]; simp)
  let δ := (Units.mk0 (rho : F) hn) ^ a
  have hδ : ord F (δ : F) = ((a : ℤ) : WithTop ℤ) := by
    change ord F ((rho : F) ^ a) = _
    rw [ord_pow, ord_uniformizer F hrho]
    simp
  let H := lamprechtHasseFunction F nu psi a hm hl Gamma δ hδ b hclass
  have hterm (x : Fin 3 → ResidueField F) :
      (nu.character (det (R F rho hrho a ha x)) : ℂ)⁻¹ *
        (psi.character ((c : F) * ((R F rho hrho a ha x).val - 1).trace) : ℂ) =
      ∏ i, H (x i) := by
    let u (i : Fin 3) := lamprechtHasseUnit F nu a hm hl δ hδ (teichmuller F (x i) : F)
      ((mem_lattice_zero_iff F).mpr (teichmuller F (x i)).property)
    have hu (i : Fin 3) : ((u i : Fˣ) : F) = 1 + (rho : F) ^ a * (teichmuller F (x i) : F) :=
      lamprechtHasseUnit_coe F nu a hm hl δ hδ _ _
    rw [diagonal_linear F rho hrho a ha psi nu c x (fun i => u i) hu]
    apply Finset.prod_congr rfl
    intro i _
    have harg : (b : F) * (δ : F) * (teichmuller F (x i) : F) / ((Gamma : Fˣ) : F) =
        (c : F) * ((rho : F) ^ a * (teichmuller F (x i) : F)) := by
      dsimp [b, δ]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [← harg]
    rfl
  have hnorm := lamprechtOdd_hasseSum_norm F nu psi a hm hl Gamma δ hδ b hclass
  have hne := lamprechtOdd_hasseSum_ne_zero F nu psi a hm hl Gamma δ hδ b hclass
  rw [lamprechtOdd F nu psi a hm hl Gamma δ hδ b hclass, hrep, hfactor,
    HasseFunction.sumPhase, phase_of_ne_zero hne, hnorm, div_eq_mul_inv, mul_pow, mul_pow]
  simp only [hterm]
  congr 1
  rw [mul_comm H.sum]
  exact AutomorphicGaussian.normalized_diagonal (ResidueField F) H

end GL3LLC.AutomorphicScalarSum
