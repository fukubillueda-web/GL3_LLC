import GL3LLC.StationaryActualDenominatorCompletion
import GL3LLC.LocalCorrectionCharacter

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryActualBetaOrder

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryActualDenominatorCompletion
open GL3LLC.CubicStationaryArithmetic

/-! Orders of the manuscript's actual Teichmuller parameter and stationary
denominator.  The nonzero residue representative and the ramification index
supply the order hypotheses used by denominator transport. -/

theorem teichmuller_uniformizer_zpow_order
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (m : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0) :
    ord E ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) =
      ((-(m : ℤ)) : WithTop ℤ) := by
  have haord : ord E (teichmuller E a : E) = 0 :=
    (mem_unitGroup_iff_ord_eq_zero E (teichmullerUnit E a ha)).1
      (teichmullerUnit_mem_unitGroup E a ha)
  rw [ord_mul, haord, ord_zpow, ord_uniformizer E hpi]
  simp

theorem ord_two_eq_zero_of_residue_char_three
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3] :
    ord E (2 : E) = (0 : WithTop ℤ) := by
  have hchar : residueCharacteristic E = 3 := ringChar.eq (ResidueField E) 3
  exact ord_natCast_eq_zero_of_lt_residueCharacteristic E (by norm_num)
    (by rw [hchar]; norm_num)

theorem actual_beta_add_base_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m d : ℕ) (hprime : ¬ 3 ∣ m)
    (hram : ramificationIndex F E = 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ord E ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
      algebraMap F E c) = ((-(S m d : ℤ)) : WithTop ℤ) := by
  exact actualStationaryXnu_order F E m d hprime hram
    ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) c
    (teichmuller_uniformizer_zpow_order E m pi hpi a ha) hc

theorem actual_beta_add_base_and_two_orders
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [CharP (ResidueField E) 3]
    (m d : ℕ) (hprime : ¬ 3 ∣ m)
    (hram : ramificationIndex F E = 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ord E ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
      algebraMap F E c) = ((-(S m d : ℤ)) : WithTop ℤ) ∧
      ord E (2 : E) = (0 : WithTop ℤ) := by
  exact ⟨actual_beta_add_base_order F E m d hprime hram pi hpi a ha c hc,
    ord_two_eq_zero_of_residue_char_three E⟩

end GL3LLC.StationaryActualBetaOrder
