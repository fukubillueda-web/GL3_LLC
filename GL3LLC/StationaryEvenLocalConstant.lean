import LanglandsFirstMainLemma.Lamprecht.Formula

/-!
# The even stationary formula for the actual finite local constant

This specializes the proved Lamprecht formula using an actual linearizer
`alpha`. For any admissible denominator `Gamma`, the stationary numerator
is represented by `Gamma * alpha`. Its order is zero and its stationary
linearization is exactly the assumed half-depth character identity.

The result is the actual computational local constant `deltaFinite`, with
no supplied complex-valued local-constant function and no additional axioms.
-/

namespace GL3LLC.StationaryEvenLocalConstant

open LanglandsFirstMainLemma

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- At even conductor, a linearizer at half depth evaluates the actual
finite local constant. The formula holds for every admissible denominator. -/
theorem deltaFinite_eq_linearizer_even
    (chi : LocalQuasiCharData F) (psi : LocalAddCharData F)
    (r : ℕ) (hm : chi.conductor = 2 * r) (hlarge : 1 < chi.conductor)
    (alpha : Fˣ)
    (halpha : ord F (alpha : F) =
      ((-((chi.conductor : ℤ) + psi.conductor)) : WithTop ℤ))
    (hlinear : ∀ u : Fˣ, u ∈ unitFiltration F r →
      chi.character u = psi.character ((alpha : F) * ((u : F) - 1)))
    (Gamma : AdmissibleGamma F chi psi) :
    deltaFinite chi psi Gamma =
      (chi.character alpha : ℂ)⁻¹ * (psi.character (alpha : F) : ℂ) := by
  let hr := lamprechtFormula_stationaryDepth F chi r 0
    (by omega) (by simpa using hm) hlarge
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
  rw [lamprechtEven F chi psi r hm hlarge Gamma c hc, hbeta, lamprechtElementaryFactor]
  have harg : ((((Gamma : Fˣ) * alpha : Fˣ) : F) / ((Gamma : Fˣ) : F)) =
      (alpha : F) := by
    simp
  rw [harg]
  simp only [map_mul, Units.val_mul]
  field_simp [Units.ne_zero (chi.character (Gamma : Fˣ)), Units.ne_zero (chi.character alpha)]

end

end GL3LLC.StationaryEvenLocalConstant
