import LanglandsFirstMainLemma.Lamprecht.Formula
import GL3LLC.StationaryQuadraticConductor

/-!
# The odd local constant from an actual quadratic coefficient

The critical Hasse function is identified term by term with the actual
quadratic phase on Teichmuller representatives. Lamprecht's proved formula
then evaluates the finite local constant for every admissible denominator.
-/

namespace GL3LLC.StationaryOddLocalConstant

open LanglandsFirstMainLemma GL3LLC.StationaryQuadraticConductor
open scoped BigOperators

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The lift-level critical Hasse value is the quadratic term left after
the actual character's linear and quadratic phases cancel. -/
theorem hasseValue_eq_quadratic
    (chi : LocalQuasiCharData F) (psi : LocalAddCharData F)
    (r : ℕ) (hm : chi.conductor = 2 * r + 1) (hlarge : 1 < chi.conductor)
    (alpha : Fˣ)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F r →
      chi.character u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (Gamma : AdmissibleGamma F chi psi)
    (delta : Fˣ) (hdelta : ord F (delta : F) = ((r : ℤ) : WithTop ℤ))
    (c : lattice F ((chi.conductor : ℤ) - (chi.conductor : ℤ)))
    (hc : (c : F) = ((Gamma : Fˣ) : F) * (alpha : F))
    (z : F) (hz : z ∈ lattice F 0) :
    lamprechtHasseValue F chi psi r hm hlarge Gamma delta hdelta c z hz =
      (psi.character ((alpha : F) * (delta : F) ^ 2 * z ^ 2 / 2) : ℂ) := by
  have hchi := hquad (lamprechtHasseUnit F chi r hm hlarge delta hdelta z hz)
    (lamprechtHasseUnit F chi r hm hlarge delta hdelta z hz).property
  simp only [lamprechtHasseUnit_coe, add_sub_cancel_left] at hchi
  have harg : (c : F) * (delta : F) * z / ((Gamma : Fˣ) : F) =
      (alpha : F) * ((delta : F) * z) := by
    rw [hc]
    field_simp [Units.ne_zero (Gamma : Fˣ)]
  have hphase : psi.character ((alpha : F) * ((delta : F) * z)) =
      psi.character ((alpha : F) * ((delta : F) * z - ((delta : F) * z) ^ 2 / 2)) *
        psi.character ((alpha : F) * (delta : F) ^ 2 * z ^ 2 / 2) := by
    rw [← ContinuousAddChar.map_add_eq_mul]
    congr 1
    ring
  rw [lamprechtHasseValue, hchi, harg, hphase, Units.val_mul]
  field_simp [Units.ne_zero
    (psi.character ((alpha : F) * ((delta : F) * z - ((delta : F) * z) ^ 2 / 2)))]

/-- At odd conductor, the actual finite local constant is the elementary
factor times the phase of the explicit residual quadratic sum. -/
theorem deltaFinite_eq_quadratic_odd
    (chi : LocalQuasiCharData F) (psi : LocalAddCharData F)
    (r : ℕ) (hm : chi.conductor = 2 * r + 1) (hlarge : 1 < chi.conductor)
    (alpha : Fˣ)
    (halpha : ord F (alpha : F) =
      ((-((chi.conductor : ℤ) + psi.conductor)) : WithTop ℤ))
    (h2 : ord F (2 : F) = 0)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F r →
      chi.character u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (Gamma : AdmissibleGamma F chi psi)
    (delta : Fˣ) (hdelta : ord F (delta : F) = ((r : ℤ) : WithTop ℤ)) :
    letI := residueFieldFintype F
    deltaFinite chi psi Gamma =
      (chi.character alpha : ℂ)⁻¹ * (psi.character (alpha : F) : ℂ) *
        phase (∑ z : ResidueField F,
          (psi.character ((alpha : F) * (delta : F) ^ 2 *
            (teichmuller F z : F) ^ 2 / 2) : ℂ)) := by
  letI := residueFieldFintype F
  have hlinear := quadratic_linearization_restrict F chi.character psi.character
    psi.conductor psi.isConductor chi.conductor r (r + 1) (by omega) (by omega)
    (by omega) (alpha : F) halpha h2 hquad
  let hr := lamprechtFormula_stationaryDepth F chi r 1 (by omega) hm hlarge
  have hcord : ord F (((Gamma : Fˣ) : F) * (alpha : F)) = 0 := by
    rw [ord_mul, Gamma.property, halpha]
    norm_cast
    omega
  let c : lattice F ((chi.conductor : ℤ) - (chi.conductor : ℤ)) :=
    ⟨((Gamma : Fˣ) : F) * (alpha : F), by
      rw [mem_lattice, hcord, sub_self]
      norm_num⟩
  have hc : latticeQuotientMk F
      (sub_le_sub_left hr.int_le_conductor (chi.conductor : ℤ)) c =
      stationaryNumeratorClass F chi psi (chi.conductor : ℤ) hr Gamma Gamma.property := by
    apply (latticeQuotientMk_eq_stationaryNumeratorClass_iff
      F chi psi (chi.conductor : ℤ) hr Gamma Gamma.property c).2
    intro x
    have hlin := hlinear (positiveUnitOfLattice F hr.pos x)
      (positiveUnitOfLattice F hr.pos x).property
    have harg : (c : F) * (x : F) / ((Gamma : Fˣ) : F) =
        (alpha : F) * (x : F) := by
      dsimp [c]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [harg]
    simpa only [coe_positiveUnitOfLattice, add_sub_cancel_left] using hlin
  have hbeta : lamprechtStationaryRepresentativeUnit F chi psi hr Gamma c hc =
      (Gamma : Fˣ) * alpha := by
    apply Units.ext
    rfl
  have hfactor : (chi.character (Gamma : Fˣ) : ℂ) *
      lamprechtElementaryFactor F chi psi Gamma ((Gamma : Fˣ) * alpha) =
      (chi.character alpha : ℂ)⁻¹ * (psi.character (alpha : F) : ℂ) := by
    rw [lamprechtElementaryFactor]
    have harg : ((((Gamma : Fˣ) * alpha : Fˣ) : F) / ((Gamma : Fˣ) : F)) =
        (alpha : F) := by simp
    rw [harg]
    simp only [map_mul, Units.val_mul]
    field_simp [Units.ne_zero (chi.character (Gamma : Fˣ)),
      Units.ne_zero (chi.character alpha)]
  have hsum :
      (lamprechtHasseFunction F chi psi r hm hlarge Gamma delta hdelta c hc).sum =
        ∑ z : ResidueField F,
          (psi.character ((alpha : F) * (delta : F) ^ 2 *
            (teichmuller F z : F) ^ 2 / 2) : ℂ) := by
    unfold HasseFunction.sum
    apply Finset.sum_congr rfl
    intro z _
    exact hasseValue_eq_quadratic F chi psi r hm hlarge alpha hquad Gamma
      delta hdelta c rfl (teichmuller F z : F)
      ((mem_lattice_zero_iff F).2 (teichmuller F z).property)
  rw [lamprechtOdd F chi psi r hm hlarge Gamma delta hdelta c hc,
    hbeta, hfactor, HasseFunction.sumPhase, hsum]

end
end GL3LLC.StationaryOddLocalConstant
