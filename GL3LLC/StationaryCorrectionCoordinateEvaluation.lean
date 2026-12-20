import GL3LLC.ManuscriptCorrectionCharacter

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries

namespace GL3LLC.StationaryCorrectionCoordinateEvaluation

open GL3LLC.LocalCorrectionCharacter GL3LLC.TruncatedCorrection
open GL3LLC.CorrectionCharacter

variable (E : Type*) [Field E] [CharZero E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- A ring coordinate identifies the actual and formal truncated unit
classes, for arbitrary units and arbitrary allowed precision. -/
theorem ringUnitToTruncatedFormal_eq_of_coordinate
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hprec : (N : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (u : (ringOfIntegers E)ˣ) (v : (PowerSeries (ResidueField E))ˣ)
    (hcoord : truncatedDVREquiv E e he h3 N hN hprec pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (u : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
        (v : PowerSeries (ResidueField E))) :
    ringUnitToTruncatedFormal E e he h3 N hN hprec pi hpi u =
      QuotientGroup.mk' (truncatedUnitKernel (ResidueField E) N) v := by
  apply (truncatedUnitsEquivQuotientUnits (ResidueField E) N hN).injective
  simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
  change (truncatedUnitsEquivQuotientUnits (ResidueField E) N hN)
      ((truncatedUnitsEquivQuotientUnits (ResidueField E) N hN).symm
        (Units.map (truncatedDVREquiv E e he h3 N hN hprec pi hpi).toMonoidHom
          (Units.map (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)).toMonoidHom u))) = _
  rw [MulEquiv.apply_symm_apply]
  change Units.map (truncatedDVREquiv E e he h3 N hN hprec pi hpi).toMonoidHom
      (Units.map (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)).toMonoidHom u) =
    quotientUnitsMap (ResidueField E) N v
  apply Units.ext
  exact hcoord

/-- Evaluate the actual ring-unit correction character from a proved
finite coordinate, using the definition of the transported character. -/
theorem ringUnitCorrectionCharacter_eq_of_coordinate
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ) (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (ringOfIntegers E)ˣ) (v : (PowerSeries (ResidueField E))ˣ)
    (hcoord : truncatedDVREquiv E e he h3 (n + 1) (Nat.succ_pos n) hprec pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (n + 1))
          (u : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (n + 1))
        (v : PowerSeries (ResidueField E))) :
    ringUnitCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord u =
      correctionValue Psi H ((v : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩) := by
  have hmap := ringUnitToTruncatedFormal_eq_of_coordinate
    E e he h3 (n + 1) (Nat.succ_pos n) hprec pi hpi u v hcoord
  rw [ringUnitCorrectionCharacter, MonoidHom.comp_apply, hmap,
    truncatedCorrectionCharacter_mk, powerSeriesCorrectionCharacter_apply]

/-- A full-depth approximation may be used to evaluate the actual unit.
The field-valued remainder is converted into ideal membership here. -/
theorem ringUnitCorrectionCharacter_eq_of_approximate_coordinate
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ) (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (actual model : (ringOfIntegers E)ˣ)
    (v : (PowerSeries (ResidueField E))ˣ)
    (hclose : ((actual : ringOfIntegers E) : E) - ((model : ringOfIntegers E) : E) ∈
      lattice E ((n + 1 : ℕ) : ℤ))
    (hcoord : truncatedDVREquiv E e he h3 (n + 1) (Nat.succ_pos n) hprec pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (n + 1))
          (model : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (n + 1))
        (v : PowerSeries (ResidueField E))) :
    ringUnitCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord actual =
      correctionValue Psi H ((v : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩) := by
  have hideal : (actual : ringOfIntegers E) - (model : ringOfIntegers E) ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (n + 1) :=
    (mem_maximalIdeal_pow_iff_mem_lattice E (n + 1) _).2 hclose
  exact (ringUnitCorrectionCharacter_eq_of_sub_mem E e he h3 pi hpi Psi H n hn
    hprec hH hHord actual model hideal).trans
    (ringUnitCorrectionCharacter_eq_of_coordinate E e he h3 pi hpi Psi H n hn
      hprec hH hHord model v hcoord)

/-- The manuscript character on a valuation-ring unit is the transported
ring-unit character, so the coordinate evaluation applies to `kappaBeta`. -/
theorem kappaBeta_on_ring_unit
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ) (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (ringOfIntegers E)ˣ) :
    GL3LLC.ManuscriptCorrectionCharacter.kappaBeta E e he h3 pi hpi Psi H
      n hn hprec hH hHord
      (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) =
        ringUnitCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord u := by
  rw [GL3LLC.ManuscriptCorrectionCharacter.kappaBeta,
    correctionCharacterOnUnits_of_mem_unitGroup]
  change ringUnitCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord
    (unitGroupMulEquivRingOfIntegers E ((unitGroupMulEquivRingOfIntegers E).symm u)) = _
  rw [MulEquiv.apply_symm_apply]

end GL3LLC.StationaryCorrectionCoordinateEvaluation
