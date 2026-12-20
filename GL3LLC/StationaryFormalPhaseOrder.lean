import GL3LLC.FormalResidue
import GL3LLC.CubicStationaryArithmetic
import Mathlib.Tactic

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StationaryFormalPhaseOrder

open GL3LLC.FormalResidue
open GL3LLC.CubicStationaryArithmetic

theorem formal_phase_order_eq_neg_S
    {k : Type*} [Field k] [CharP k 3]
    (m d : Nat) (hprime : ¬ 3 ∣ m)
    (a : k) (ha : a ≠ 0)
    (C : k⸨X⸩) (hC0 : C ≠ 0)
    (hCord : C.order = -(d : Int)) :
    (phase (m : Int) a C).order = -(S m d : Int) := by
  have hmInt : ¬ (3 : Int) ∣ (m : Int) := by
    exact_mod_cast hprime
  have hu : monomial (m : Int) a ≠ 0 := by
    simp [monomial, ha]
  have hc3 : C ^ 3 ≠ 0 := pow_ne_zero 3 hC0
  have hx : phase (m : Int) a C ≠ 0 :=
    phase_ne_zero (m : Int) hmInt a ha C
  have huord : (monomial (m : Int) a).order = -(m : Int) := by
    simp [monomial, HahnSeries.order_single ha]
  have hc3ord : (C ^ 3).order = -(3 * d : Nat) := by
    rw [HahnSeries.order_pow, hCord]
    simp
  have hneq : (monomial (m : Int) a).order ≠ (C ^ 3).order := by
    rw [huord, hc3ord]
    intro h
    apply hprime
    refine ⟨d, ?_⟩
    have hz : (m : Int) = 3 * (d : Int) := by
      omega
    exact_mod_cast hz
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hltTop :
        (monomial (m : Int) a).orderTop < (C ^ 3).orderTop := by
      calc
        (monomial (m : Int) a).orderTop =
            ((monomial (m : Int) a).order : WithTop Int) :=
          (HahnSeries.order_eq_orderTop_of_ne_zero hu).symm
        _ < ((C ^ 3).order : WithTop Int) :=
          (WithTop.coe_lt_coe).2 hlt
        _ = (C ^ 3).orderTop :=
          HahnSeries.order_eq_orderTop_of_ne_zero hc3
    have hxTop := HahnSeries.orderTop_add_eq_left hltTop
    have hxord :
        (phase (m : Int) a C).order =
          (monomial (m : Int) a).order := by
      apply WithTop.coe_eq_coe.mp
      calc
        ((phase (m : Int) a C).order : WithTop Int) =
            (phase (m : Int) a C).orderTop :=
          HahnSeries.order_eq_orderTop_of_ne_zero hx
        _ = (monomial (m : Int) a).orderTop := by
          simpa [phase] using hxTop
        _ = ((monomial (m : Int) a).order : WithTop Int) :=
          (HahnSeries.order_eq_orderTop_of_ne_zero hu).symm
    rw [hxord, huord]
    have hdm : 3 * d ≤ m := by
      rw [huord, hc3ord] at hlt
      omega
    rw [S, Nat.max_eq_left hdm]
  · have hgtTop :
        (C ^ 3).orderTop < (monomial (m : Int) a).orderTop := by
      calc
        (C ^ 3).orderTop =
            ((C ^ 3).order : WithTop Int) :=
          (HahnSeries.order_eq_orderTop_of_ne_zero hc3).symm
        _ < ((monomial (m : Int) a).order : WithTop Int) :=
          (WithTop.coe_lt_coe).2 hgt
        _ = (monomial (m : Int) a).orderTop :=
          HahnSeries.order_eq_orderTop_of_ne_zero hu
    have hxTop := HahnSeries.orderTop_add_eq_right hgtTop
    have hxord :
        (phase (m : Int) a C).order = (C ^ 3).order := by
      apply WithTop.coe_eq_coe.mp
      calc
        ((phase (m : Int) a C).order : WithTop Int) =
            (phase (m : Int) a C).orderTop :=
          HahnSeries.order_eq_orderTop_of_ne_zero hx
        _ = (C ^ 3).orderTop := by
          simpa [phase] using hxTop
        _ = ((C ^ 3).order : WithTop Int) :=
          (HahnSeries.order_eq_orderTop_of_ne_zero hc3).symm
    rw [hxord, hc3ord]
    have hmd : m ≤ 3 * d := by
      rw [huord, hc3ord] at hgt
      omega
    rw [S, Nat.max_eq_right hmd]

end GL3LLC.StationaryFormalPhaseOrder

