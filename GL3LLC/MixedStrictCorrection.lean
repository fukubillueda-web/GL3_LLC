import GL3LLC.LocalCorrectionCharacter
import Mathlib.Tactic

open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries
open LanglandsFirstMainLemma
open Polynomial

namespace GL3LLC.MixedStrictCorrection

open GL3LLC
open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter

/-!  The manuscript character on the whole multiplicative group.  The
existing local construction has already proved the exact decomposition
`Eˣ = unitGroup(E) * <pi>`; this definition is its manuscript-facing name.
No extension or matching identity is postulated here. -/

noncomputable def actualCorrectionCharacter
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    Eˣ →* ℂˣ :=
  correctionCharacterOnUnits E e he h3 pi hpi Psi H n hn hprec hH hHord

@[simp] theorem actualCorrectionCharacter_apply
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) (u : Eˣ) :
    actualCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord u =
      correctionCharacterOnUnits E e he h3 pi hpi Psi H n hn hprec hH hHord u := rfl

theorem actualCorrectionCharacter_beta_one
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : ResidueField E) (hz : z ≠ 0) (m : ℤ) :
    actualCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord
      (teichmullerUnit E z hz * (unitGroupUniformizerUnit E pi hpi) ^ (-m)) = 1 := by
  exact correctionCharacterOnUnits_normalized_parameter_one
    E e he h3 pi hpi Psi H n hn hprec hH hHord z hz m

/-- Exact Swan depth on the actual field-unit type, assuming the already
proved formal leading-unit witness. -/
theorem actualCorrectionCharacter_exact_depth_of_formal
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (hnontriv : ∃ z : ResidueField E,
      correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1) :
    (∃ u : Eˣ,
      u ∈ unitFiltration E n ∧
        actualCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord u ≠ 1) ∧
    (∀ u : Eˣ, u ∈ unitFiltration E (n + 1) →
      actualCorrectionCharacter E e he h3 pi hpi Psi H n hn hprec hH hHord u = 1) := by
  obtain ⟨hdepth, htriv⟩ :=
    unitGroupCorrectionCharacter_exact_depth_of_formal
      E e he h3 pi hpi Psi H n hn hprec hH hHord hnontriv
  constructor
  · obtain ⟨u, hu, hune⟩ := hdepth
    refine ⟨(u : Eˣ), hu, ?_⟩
    change correctionCharacterOnUnits E e he h3 pi hpi Psi H n hn hprec hH hHord
      (u : Eˣ) ≠ 1
    rw [correctionCharacterOnUnits_of_mem_unitGroup
      E e he h3 pi hpi Psi H n hn hprec hH hHord u]
    exact hune
  · intro u hu
    have hlat : (u : E) - 1 ∈ lattice E ((n + 1 : ℕ) : ℤ) :=
      (mem_unitFiltration_succ_iff_sub_mem_lattice E n u).1 hu
    rw [mem_lattice] at hlat
    obtain ⟨v, hv, hvfil⟩ :=
      unitGroup_of_order_one_error E (n + 1) n hn (by omega) (u : E) hlat
    have huv : (v : Eˣ) = u := by
      rw [hv]
      apply Units.ext
      rfl
    rw [← huv]
    change correctionCharacterOnUnits E e he h3 pi hpi Psi H n hn hprec hH hHord
      (v : Eˣ) = 1
    rw [correctionCharacterOnUnits_of_mem_unitGroup
      E e he h3 pi hpi Psi H n hn hprec hH hHord v]
    exact htriv v hvfil

theorem unitGroupUnitPart_algebraMap_of_unit
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (u : unitGroup F) :
    unitGroupUnitPart E pi hpi
        (Units.map (algebraMap F E).toMonoidHom (u : Fˣ)) =
      (unitGroupMulEquivRingOfIntegers E).symm
        (Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom
          (unitGroupMulEquivRingOfIntegers F u)) := by
  have huord : ord F (u : Fˣ) = 0 :=
    (mem_unitGroup_iff_ord_eq_zero F (u : Fˣ)).1 u.property
  have hmapord : ord E (algebraMap F E (u : Fˣ)) = 0 := by
    rw [ord_algebraMap, huord]
    simp
  have horder : unitGroupOrderOfUnit E
      (Units.map (algebraMap F E).toMonoidHom (u : Fˣ)) = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec E
      (Units.map (algebraMap F E).toMonoidHom (u : Fˣ))]
    simpa using hmapord
  apply Subtype.ext
  apply Units.ext
  simp only [unitGroupUnitPart, Units.val_mul, Units.val_zpow_eq_zpow_val,
    horder, neg_zero, zpow_zero, Units.val_one, mul_one]
  change algebraMap F E (u : Fˣ) = algebraMap F E (u : Fˣ)
  rfl

/-! In the strict range, the character is trivial on the image of the whole
base multiplicative group, not only on its valuation-zero subgroup. -/
set_option maxHeartbeats 1000000 in
theorem actualCorrectionCharacter_strict_base_restriction
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d : ℤ)
    (hderiv :
      ord E (aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩) (hH : H ≠ 0)
    (hHord : H.order = -(correctionDepth w m : ℤ))
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ)) :
    ∃ eF : ℤ, ∃ heE : 0 < 3 * eF,
      ∃ h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ),
        ∃ hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF,
          ∀ x : Fˣ,
            actualCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H
              (correctionDepth w m) (by dsimp [correctionDepth]; omega)
              hprec hH hHord
              (Units.map (algebraMap F E).toMonoidHom x) = 1 := by
  obtain ⟨eF, heE, h3E, hprec, hbase⟩ :=
    cubicExtensionUnitGroupCorrectionCharacter_base_restriction
      F E hdegree hres hchar h3ne pi hpi d hderiv w m hlo hhi hwd
      Psi H hH hHord hm
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  let rho : ringOfIntegers F :=
    ⟨Algebra.norm F (pi : E), by
      have hnorm := ord_norm F E (pi : E)
      rw [hres, one_nsmul, ord_uniformizer E hpi] at hnorm
      exact (mem_lattice_zero_iff F).1 (by
        rw [mem_lattice, hnorm]
        simp)⟩
  have hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F) := by
    apply (ord_eq_one_iff_isUniformizer F (rho : F)).1
    have hnorm := ord_norm F E (pi : E)
    rw [hres, one_nsmul, ord_uniformizer E hpi] at hnorm
    simpa [rho] using hnorm
  let rhoU : Fˣ := Units.mk0 (rho : F) (by
    intro hz
    have hnorm := ord_uniformizer F hrho
    rw [hz, ord_zero] at hnorm
    simp at hnorm)
  have hrhoUnit : unitGroupUniformizerUnit F rho hrho = rhoU := by
    apply Units.ext
    rfl
  obtain ⟨uNorm, huNorm, huNormChar⟩ :=
    cubicNormUniformizerErrorCorrectionCharacter_one
      F E hdegree hres hchar h3ne pi hpi eF heE h3E d hderiv w m hlo hhi
      hwd Psi H hprec hH hHord
  have hbaseunit : ∀ u : unitGroup F,
      actualCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H
        (correctionDepth w m) (by dsimp [correctionDepth]; omega)
        hprec hH hHord
        (Units.map (algebraMap F E).toMonoidHom (u : Fˣ)) = 1 := by
    intro u
    rw [actualCorrectionCharacter, correctionCharacterOnUnits_eq_unitPart]
    rw [unitGroupUnitPart_algebraMap_of_unit F E pi hpi u]
    exact hbase (unitGroupMulEquivRingOfIntegers F u)
  have hnormord :
      ord E (algebraMap F E (rhoU : F)) = (3 : WithTop ℤ) := by
    have hrhoord : ord F (rhoU : F) = (1 : WithTop ℤ) := by
      have hnorm := ord_norm F E (pi : E)
      rw [hres, one_nsmul, ord_uniformizer E hpi] at hnorm
      simpa [rho, rhoU] using hnorm
    rw [ord_algebraMap, hram, hrhoord]
    norm_num
  have hnormorder :
      unitGroupOrderOfUnit E
        (Units.map (algebraMap F E).toMonoidHom rhoU) = 3 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec E
      (Units.map (algebraMap F E).toMonoidHom rhoU)]
    exact hnormord
  have hnormpart :
      unitGroupUnitPart E pi hpi
          (Units.map (algebraMap F E).toMonoidHom rhoU) = uNorm := by
    apply Subtype.ext
    apply Units.ext
    dsimp [unitGroupUnitPart]
    simp only [Units.val_zpow_eq_zpow_val]
    change (algebraMap F E (rhoU : F)) *
        ((unitGroupUniformizerUnit E pi hpi : E) ^
          (-(unitGroupOrderOfUnit E
            (Units.map (algebraMap F E).toMonoidHom rhoU)))) =
      ((uNorm.1 : Eˣ) : E)
    rw [hnormorder]
    rw [huNorm]
    simp [unitGroupUniformizerUnit, rhoU, rho, div_eq_mul_inv]
    field_simp [hpi.ne_zero]
    all_goals exact Or.inl trivial
  have hnormchar :
      actualCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H
        (correctionDepth w m) (by dsimp [correctionDepth]; omega)
        hprec hH hHord
        (Units.map (algebraMap F E).toMonoidHom rhoU) = 1 := by
    rw [actualCorrectionCharacter, correctionCharacterOnUnits_eq_unitPart,
      hnormpart]
    exact huNormChar
  refine ⟨eF, heE, h3E, hprec, ?_⟩
  intro x
  let ux : unitGroup F := unitGroupUnitPart F rho hrho x
  have hdecomp := unitGroupUnitPart_decomposition F rho hrho x
  have hmapdecomp := congrArg
    (Units.map (algebraMap F E).toMonoidHom) hdecomp
  let phi := actualCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H
    (correctionDepth w m) (by dsimp [correctionDepth]; omega)
    hprec hH hHord
  have hchar := congrArg phi hmapdecomp
  have hchar' : phi ((Units.map (algebraMap F E).toMonoidHom (ux : Fˣ)) *
      (Units.map (algebraMap F E).toMonoidHom rhoU) ^
        (unitGroupOrderOfUnit F x)) =
      phi (Units.map (algebraMap F E).toMonoidHom x) := by
    simpa [ux, rhoU, hrhoUnit] using hchar
  calc
    phi (Units.map (algebraMap F E).toMonoidHom x) =
        phi ((Units.map (algebraMap F E).toMonoidHom (ux : Fˣ)) *
          (Units.map (algebraMap F E).toMonoidHom rhoU) ^
            (unitGroupOrderOfUnit F x)) := hchar'.symm
    _ = phi (Units.map (algebraMap F E).toMonoidHom (ux : Fˣ)) *
        phi ((Units.map (algebraMap F E).toMonoidHom rhoU) ^
          (unitGroupOrderOfUnit F x)) := map_mul phi _ _
    _ = 1 := by
      rw [map_zpow, hbaseunit ux, hnormchar, one_zpow, one_mul]

end GL3LLC.MixedStrictCorrection
