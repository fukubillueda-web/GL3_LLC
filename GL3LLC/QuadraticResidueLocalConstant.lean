import GL3LLC.CubicQuadraticGauss
import LanglandsFirstMainLemma.Delta.ResidueFormula

/-!
# The actual tame quadratic local constant

This is a specialization of the already proved FML conductor-one formula.
The residual quadratic character, the additive normalization, and the
positive square root in the manuscript's Gaussian are explicit.
-/

namespace GL3LLC.QuadraticResidueLocalConstant

open LanglandsFirstMainLemma

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Exact conductor-zero data for a character trivial on all local units. -/
noncomputable def unramifiedCharData (chi : ContinuousQuasiChar F)
    (hunit : QuasiCharTrivialOnUnitFiltration F chi 0) : LocalQuasiCharData F :=
  ⟨chi, 0, hunit, fun _ _ => Nat.zero_le _⟩

/-- The actual unramified local constant in the same additive normalization. -/
theorem deltaFinite_eq_uniformizer_inv
    (chi : LocalQuasiCharData F) (hchi : chi.conductor = 0)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (pi : Fˣ) (hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F))
    (Gamma : AdmissibleGamma F chi psi) :
    deltaFinite chi psi Gamma = (chi.character pi : ℂ)⁻¹ := by
  let gamma : AdmissibleGamma F chi psi := ⟨pi⁻¹, by
    simp only [Units.val_inv_eq_inv_val, ord_inv, ord_uniformizer F hpi]
    simp [hchi, hpsi]⟩
  rw [deltaFinite_gamma_independent chi psi gamma Gamma,
    deltaFinite_conductor_zero F chi hchi psi gamma]
  simp [gamma]

/-- Quadratic residue restriction determines the exact local conductor. -/
theorem isConductor_one_of_quadratic_units
    (hchar : ringChar (ResidueField F) ≠ 2)
    (chi : ContinuousQuasiChar F)
    (hunit : ∀ u : unitGroup F,
      letI := residueFieldFintype F
      (chi (u : Fˣ) : ℂ) =
        finiteQuadraticChar (ResidueField F) (residueUnits F u : ResidueField F)) :
    IsMultiplicativeConductor F chi 1 := by
  letI := residueFieldFintype F
  have htriv : QuasiCharTrivialOnUnitFiltration F chi 1 := by
    intro u hu
    let v : unitGroup F := ⟨u, unitFiltration_antitone F (by omega : 0 ≤ 1) hu⟩
    have hv : residueUnits F v = 1 := by
      rw [← MonoidHom.mem_ker, residueUnits_ker F]
      exact (mem_unitFiltrationInside F (by omega : 0 ≤ 1) v).2 hu
    apply Units.ext
    change (chi (v : Fˣ) : ℂ) = 1
    rw [hunit, hv]
    simp
  refine ⟨htriv, ?_⟩
  intro r hr
  by_contra h
  have hr0 : r = 0 := by omega
  subst r
  apply finiteQuadraticChar_ne_one (ResidueField F) hchar
  ext z
  have h := hunit (teichmullerLocalUnits F z)
  rw [residueUnits_teichmullerLocalUnits, hr _ (teichmullerLocalUnits F z).property] at h
  simpa using h.symm

/-- Exact data attached to an actual character with quadratic residue
restriction; the conductor is proved, rather than supplied. -/
noncomputable def quadraticResidueCharData
    (hchar : ringChar (ResidueField F) ≠ 2)
    (chi : ContinuousQuasiChar F)
    (hunit : ∀ u : unitGroup F,
      letI := residueFieldFintype F
      (chi (u : Fˣ) : ℂ) =
        finiteQuadraticChar (ResidueField F) (residueUnits F u : ResidueField F)) :
    LocalQuasiCharData F :=
  ⟨chi, 1, isConductor_one_of_quadratic_units F hchar chi hunit⟩

/-- An actual tame character with quadratic residue restriction has local
constant `G(1)` when the fixed additive character has conductor minus one. -/
theorem deltaFinite_eq_G_one
    (hchar : ringChar (ResidueField F) ≠ 2)
    (chi : LocalQuasiCharData F) (hchi : chi.conductor = 1)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (Psi : FiniteAddChar (ResidueField F)) (hPsi : Psi ≠ 1)
    (hnorm : ∀ z : ResidueField F,
      (psi.character (teichmuller F z : F) : ℂ) = Psi z)
    (hunit : ∀ u : unitGroup F,
      letI := residueFieldFintype F
      (chi.character (u : Fˣ) : ℂ) =
        finiteQuadraticChar (ResidueField F) (residueUnits F u : ResidueField F))
    (Gamma : AdmissibleGamma F chi psi) :
    letI := residueFieldFintype F
    deltaFinite chi psi Gamma = CubicQuadraticGauss.G (ResidueField F) Psi 1 := by
  letI := residueFieldFintype F
  let gamma : AdmissibleGamma F chi psi := ⟨1, by simp [hchi, hpsi]⟩
  have hgamma : ord F ((gamma : Fˣ) : F) = ((psi.conductor + 1 : ℤ) : WithTop ℤ) := by
    simp [gamma, hpsi]
  have hmul : residualMulChar F chi = finiteQuadraticChar (ResidueField F) := by
    ext z
    rw [residualMulChar_apply_unit, hunit, residueUnits_teichmullerLocalUnits]
  have hadd : residualAddChar F psi (gamma : Fˣ) hgamma = Psi := by
    ext z
    simpa [residualAddChar, gamma] using hnorm z
  have hsum : finiteGaussSum chi psi gamma = quadraticSum Psi 2 0 := by
    rw [finiteGaussSum_conductor_one F chi hchi psi gamma]
    rw [hmul, hadd, langlandsGaussSum,
      (finiteQuadraticChar_isQuadratic (ResidueField F)).inv, neg_neg]
    rw [quadraticSum_eq_gaussSum hchar hPsi (Ring.two_ne_zero hchar) 0]
    simp [div_self (Ring.two_ne_zero hchar)]
  rw [deltaFinite_gamma_independent chi psi gamma Gamma]
  rw [deltaFinite, hsum]
  simp only [gamma, map_one, Units.val_one, one_mul]
  simpa [quadraticPhase] using
    (CubicQuadraticGauss.G_eq_quadraticPhase (ResidueField F) hchar Psi hPsi
      1 one_ne_zero).symm

end GL3LLC.QuadraticResidueLocalConstant
