import GL3LLC.LocalCorrectionCharacter
import GL3LLC.MixedStrictCorrection

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries
open Polynomial

namespace GL3LLC.ManuscriptCorrectionCharacter

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionCharacter

/-!
This module packages the already-constructed local correction character in the
manuscript's field-level notation.  The definition is on the full multiplicative
group `Kˣ`; its unit-part construction makes the value on the selected
uniformizer equal to one.  The remaining stationary and representation-theoretic
bridges are deliberately not folded into this definition.
-/

noncomputable def kappaBeta
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) : Kˣ →* ℂˣ :=
  correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn hprec hH hHord

noncomputable def normalizedBetaUnit
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (a : ResidueField K) (ha : a ≠ 0) (m : ℤ) : Kˣ :=
  teichmullerUnit K a ha * (unitGroupUniformizerUnit K pi hpi) ^ (-m)

theorem kappaBeta_normalizedBeta_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (a : ResidueField K) (ha : a ≠ 0) (m : ℤ) :
    kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord
      (normalizedBetaUnit K pi hpi a ha m) = 1 := by
  rw [kappaBeta, normalizedBetaUnit, map_mul, map_zpow,
    correctionCharacterOnUnits_teichmuller_one K e he h3 pi hpi Psi H n hn
      hprec hH hHord a ha,
    correctionCharacterOnUnits_uniformizer K e he h3 pi hpi Psi H n hn
      hprec hH hHord,
    one_zpow, one_mul]

private theorem unitFiltration_mem_unitGroup
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (hn : 0 < n) (u : Kˣ)
    (hu : u ∈ unitFiltration K n) : u ∈ unitGroup K := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [hq] at hu
  have hlat : ((u : Kˣ) : K) - 1 ∈
      lattice K ((q + 1 : ℕ) : ℤ) := by
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice K q u).1 hu
  have horder : (((q + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      ord K (((u : Kˣ) : K) - 1) := by
    rw [mem_lattice] at hlat
    exact hlat
  have hqpos : (0 : WithTop ℤ) < ((q + 1 : ℕ) : ℤ) := by
    have : (0 : ℤ) < (q + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos q)
    exact_mod_cast this
  have hdiffpos : (0 : WithTop ℤ) < ord K (((u : Kˣ) : K) - 1) :=
    lt_of_lt_of_le hqpos horder
  have hdiffne : ord K (((u : Kˣ) : K) - 1) ≠ ord K (1 : K) := by
    rw [ord_one]
    exact ne_of_gt hdiffpos
  have huord : ord K (u : K) = 0 := by
    rw [show (u : K) = ((u : Kˣ) : K) - 1 + 1 by ring,
      ord_add_eq_min K hdiffne, ord_one,
      min_eq_right (le_of_lt hdiffpos)]
  exact (mem_unitGroup_iff_ord_eq_zero K u).2 huord

theorem kappaBeta_exact_depth_of_formal
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (hnontriv : ∃ z : ResidueField K,
      correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1) :
    (∃ u : Kˣ,
      u ∈ unitFiltration K n ∧
        kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord u ≠ 1) ∧
    (∀ u : Kˣ, u ∈ unitFiltration K (n + 1) →
      kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord u = 1) := by
  obtain ⟨⟨u, hu, hne⟩, htriv⟩ :=
    unitGroupCorrectionCharacter_exact_depth_of_formal
      K e he h3 pi hpi Psi H n hn hprec hH hHord hnontriv
  constructor
  · refine ⟨(u : Kˣ), hu, ?_⟩
    have hchar := correctionCharacterOnUnits_of_mem_unitGroup
      K e he h3 pi hpi Psi H n hn hprec hH hHord u
    rw [kappaBeta, hchar]
    exact hne
  · intro v hv
    let vG : unitGroup K :=
      ⟨v, unitFiltration_mem_unitGroup K (Nat.succ_pos n) v hv⟩
    have hvG : (vG : Kˣ) ∈ unitFiltration K (n + 1) := by
      simpa [vG] using hv
    have htrivG := htriv vG hvG
    have hchar := correctionCharacterOnUnits_of_mem_unitGroup
      K e he h3 pi hpi Psi H n hn hprec hH hHord vG
    rw [kappaBeta, hchar]
    exact htrivG

theorem kappaBeta_base_unit_one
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
    (H : (ResidueField E)⸨X⸩)
    (hH : H ≠ 0)
    (hHord : H.order = -(correctionDepth w m : ℤ))
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ)) :
    ∃ eF : ℤ, ∃ heE : 0 < 3 * eF,
      ∃ h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ),
        ∃ hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF,
          ∀ uF : (ringOfIntegers F)ˣ,
            kappaBeta E (3 * eF) heE h3E pi hpi Psi H
              (correctionDepth w m)
              (by dsimp [correctionDepth]; omega)
              hprec hH hHord
              (((unitGroupMulEquivRingOfIntegers E).symm
                (Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom uF) :
                unitGroup E) : Eˣ) = 1 := by
  obtain ⟨eF, heE, h3E, hprec, hbase⟩ :=
    cubicExtensionUnitGroupCorrectionCharacter_base_restriction
      F E hdegree hres hchar h3ne pi hpi d hderiv w m hlo hhi hwd Psi H hH hHord hm
  refine ⟨eF, heE, h3E, hprec, ?_⟩
  intro uF
  let uG : unitGroup E :=
    (unitGroupMulEquivRingOfIntegers E).symm
      (Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom uF)
  have hchar := correctionCharacterOnUnits_of_mem_unitGroup
    E (3 * eF) heE h3E pi hpi Psi H (correctionDepth w m)
      (by dsimp [correctionDepth]; omega) hprec hH hHord uG
  rw [kappaBeta, hchar]
  exact hbase uF

theorem kappaBeta_base_uniformizer_one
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
    (eF : ℤ) (heE : 0 < 3 * eF)
    (h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ))
    (d : ℤ)
    (hderiv :
      ord E (aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF)
    (hH : H ≠ 0)
    (hHord : H.order = -(correctionDepth w m : ℤ))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (hnormrho : (rho : F) = Algebra.norm F (pi : E)) :
    kappaBeta E (3 * eF) heE h3E pi hpi Psi H
      (correctionDepth w m) (by dsimp [correctionDepth]; omega)
      hprec hH hHord
      (Units.map (algebraMap F E).toMonoidHom
        (unitGroupUniformizerUnit F rho hrho)) = 1 := by
  let n := correctionDepth w m
  obtain ⟨u, huval, hchar⟩ :=
    cubicNormUniformizerErrorCorrectionCharacter_one
      F E hdegree hres hchar h3ne pi hpi eF heE h3E d hderiv
      w m hlo hhi hwd Psi H hprec hH hHord
  let v : Eˣ := Units.map (algebraMap F E).toMonoidHom
    (unitGroupUniformizerUnit F rho hrho)
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hvord : unitGroupOrderOfUnit E v = 3 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec E v]
    change ord E (algebraMap F E (rho : F)) = (3 : WithTop ℤ)
    rw [ord_algebraMap, hram, ord_uniformizer F hrho]
    norm_num
  have hpart : unitGroupUnitPart E pi hpi v = u := by
    apply Subtype.ext
    apply Units.ext
    dsimp [unitGroupUnitPart]
    simp only [Units.val_zpow_eq_zpow_val]
    change (v : E) *
        ((unitGroupUniformizerUnit E pi hpi : Eˣ) : E) ^
          (-(unitGroupOrderOfUnit E v)) = ((u : Eˣ) : E)
    rw [hvord, huval]
    simp [v, unitGroupUniformizerUnit, hnormrho]
    field_simp [hpi.ne_zero]
  rw [kappaBeta, correctionCharacterOnUnits_eq_unitPart
    E (3 * eF) heE h3E pi hpi Psi H n
    (by dsimp [n, correctionDepth]; omega) hprec hH hHord v, hpart]
  exact hchar

theorem kappaBeta_strict_base_restriction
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
            kappaBeta E (3 * eF) heE h3E pi hpi Psi H
              (correctionDepth w m)
              (by dsimp [correctionDepth]; omega)
              hprec hH hHord
              (Units.map (algebraMap F E).toMonoidHom x) = 1 := by
  simpa [kappaBeta] using
    (GL3LLC.MixedStrictCorrection.actualCorrectionCharacter_strict_base_restriction
      F E hdegree hres hchar h3ne pi hpi d hderiv w m hlo hhi hwd Psi H hH hHord hm)

/- The leading-unit formula is now stated for the actual quasi-character on
   the full multiplicative group, not only for its unit-group restriction. -/
theorem kappaBeta_principal_value
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (w m : ℕ) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField K)
    (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField K)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ e)
    (z : ResidueField K) :
    letI : CharP (ResidueField K) 3 :=
      residueField_charP_three_of_ord_three_pos K e he h3
    let n := correctionDepth w m
    let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
    let hn : 0 < n := by
      dsimp [n, correctionDepth]
      omega
    let hHord : H.order = -(n : ℤ) := by
      obtain ⟨hord, _⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      dsimp [H, n, correctionDepth]
      rw [hord]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    let hH : H ≠ 0 := by
      obtain ⟨_, hlead⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      intro hzero
      have hc := congrArg HahnSeries.leadingCoeff hzero
      rw [hlead] at hc
      have hmcast : (m : ResidueField K) ≠ 0 := by
        intro hm0
        apply hm
        exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
          (by simpa using hm0)
      have hleadne :
          (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
          (inv_ne_zero (pow_ne_zero 3 hD0))
      exact hleadne (by simpa using hc)
    kappaBeta K e he h3 pi hpi Psi H n hn hprec hH hHord
      ((unitGroupMulEquivRingOfIntegers K).symm
        (localPrincipalRingUnit K pi hpi n hn z)) =
      Psi (z / (a * D0 ^ 3)) := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos K e he h3
  dsimp
  let n := correctionDepth w m
  let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
  have hn : 0 < n := by
    dsimp [n, correctionDepth]
    omega
  obtain ⟨hHord0, hHlead⟩ :=
    manuscriptCorrectionH_order_and_leadingCoeff
      (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
  have hHord : H.order = -(n : ℤ) := by
    dsimp [H, n, correctionDepth]
    rw [hHord0]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hH : H ≠ 0 := by
    intro hzero
    have hc := congrArg HahnSeries.leadingCoeff hzero
    rw [hHlead] at hc
    have hmcast : (m : ResidueField K) ≠ 0 := by
      intro hm0
      apply hm
      exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
        (by simpa using hm0)
    have hleadne :
        (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
        (inv_ne_zero (pow_ne_zero 3 hD0))
    exact hleadne (by simpa using hc)
  let uG : unitGroup K :=
    (unitGroupMulEquivRingOfIntegers K).symm
      (localPrincipalRingUnit K pi hpi n hn z)
  have hunit :=
    manuscriptUnitGroupCorrectionCharacter_principal_value
      K e he h3 pi hpi Psi w m hhi R a D0 ha hD0 Wc Dc hW0 hDc0 hm hprec z
  change correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord (uG : Kˣ) = _
  rw [correctionCharacterOnUnits_of_mem_unitGroup
    K e he h3 pi hpi Psi H n hn hprec hH hHord uG]
  exact hunit

end GL3LLC.ManuscriptCorrectionCharacter
