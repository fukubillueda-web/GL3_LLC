import GL3LLC.CorrectionFieldJets
import GL3LLC.CubicTraceImage
import LanglandsFirstMainLemma.Delta.ResidueFormula

/-!
# The common residue field and the character it inherits from the base

Use the canonical residue isomorphism and the reduction of the given
additive character. The formula for the prescribed manuscript character
is obtained whenever its stated normalization holds.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicResidueData

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The nontrivial residual character of the specified base character. -/
def basePsi (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) :
    FiniteAddChar (ResidueField F) :=
  residualAddChar F psi 1 (by simp [hpsi])

theorem basePsi_ne_one (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) :
    basePsi F psi hpsi ≠ 1 :=
  residualAddChar_ne_one F psi 1 _

theorem basePsi_normalization (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (t : ResidueField F) :
    (psi.character (teichmuller F t : F) : ℂ) = basePsi F psi hpsi t := by
  simp [basePsi, residualAddChar]

theorem basePsi_eq (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (Psi : FiniteAddChar (ResidueField F))
    (hnorm : ∀ t : ResidueField F, (psi.character (teichmuller F t : F) : ℂ) = Psi t) :
    basePsi F psi hpsi = Psi := by
  ext t
  exact (basePsi_normalization F psi hpsi t).symm.trans (hnorm t)

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E]

theorem ramification_three (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1) :
    ramificationIndex F E = 3 := by
  have h := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg, hres, mul_one] at h
  exact h.symm

/-- The isomorphism is the residue map induced by F → E. -/
def commonResidue (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1) :
    ResidueField F ≃+* ResidueField E :=
  CorrectionFieldJets.residueFieldEquiv_of_cubic_totally_ramified F E hdeg
    (ramification_three F E hdeg hres)

theorem commonResidue_apply (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (z : ResidueField F) :
    commonResidue F E hdeg hres z = extensionResidueMap F E z := rfl

def extensionPsi (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) :
    FiniteAddChar (ResidueField E) :=
  (basePsi F psi hpsi).compAddMonoidHom (commonResidue F E hdeg hres).symm.toAddMonoidHom

theorem extensionPsi_compat (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) (z : ResidueField F) :
    extensionPsi F E hdeg hres psi hpsi (commonResidue F E hdeg hres z) =
      basePsi F psi hpsi z := by
  change basePsi F psi hpsi ((commonResidue F E hdeg hres).symm
    (commonResidue F E hdeg hres z)) = _
  rw [RingEquiv.symm_apply_apply]

end

end GL3LLC.CubicResidueData
