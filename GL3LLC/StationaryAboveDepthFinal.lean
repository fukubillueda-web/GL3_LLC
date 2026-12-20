import GL3LLC.StationaryAboveDepthFormal
import GL3LLC.StationaryAboveDepthArithmetic
import GL3LLC.StationaryFormalPhaseOrder
import GL3LLC.StationaryCorrection
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StationaryAboveDepthFinal

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.ResidualCharThree
open GL3LLC.StationaryCorrection
open GL3LLC.StationaryAboveDepthFormal
open GL3LLC.StationaryFormalPhaseOrder

theorem correctionValue_eq_one_above_stationary_depth
    {k : Type*} [Field k] [Fintype k] [CharP k 3]
    (psi0 : FiniteAddChar (ZMod 3))
    (m w d : Nat) (hprime : ¬ 3 ∣ m)
    (a : k) (ha : a ≠ 0)
    (A W C D : k⸨X⸩)
    (hA0 : A ≠ 0) (hC0 : C ≠ 0) (hD0 : D ≠ 0)
    (hAord : A.order = 0)
    (hCord : C.order = -(d : Int))
    (hDord : D.order = (w : Int))
    (hAW : A ^ 3 = W)
    (hdj : d < statDepth m w d) :
    correctionValue (absoluteTraceAddCharThreeUnits k psi0)
        (actualNegativeCorrectionCoefficient (m : Int) a W D)
        (phase (m : Int) a C) = 1 := by
  letI : CharP (k⸨X⸩) 3 :=
    CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩)
      3 (by norm_num)
  have hmInt : ¬ (3 : Int) ∣ (m : Int) := by
    exact_mod_cast hprime
  have hP0 : phase (m : Int) a C ≠ 0 :=
    phase_ne_zero (m : Int) hmInt a ha C
  have hPord :
      (phase (m : Int) a C).order = -(S m d : Int) :=
    formal_phase_order_eq_neg_S m d hprime a ha C hC0 hCord
  have hpos :
      0 < (S m d : Int) - (w : Int) - 2 * (d : Int) :=
    above_stationary_formal_order_positive hdj
  have h20 : (2 : k⸨X⸩) ≠ 0 := by
    intro h
    have hdvd : (3 : Nat) ∣ 2 :=
      (CharP.cast_eq_zero_iff (k⸨X⸩) 3 2).mp h
    norm_num at hdvd
  have h2ord : ((2 : k⸨X⸩).order) = 0 := by
    simpa only [map_ofNat] using
      (HahnSeries.order_C (R := k) (Γ := Int) (r := (2 : k)))
  have hzero :=
    normalized_formal_logResidue_zero_above_depth
      (w : Int) (d : Int) (S m d : Int)
      C A D (phase (m : Int) a C)
      hC0 hA0 hD0 hP0 h20
      hCord hAord hDord hPord h2ord hpos
  have hbridge :=
    stationaryCorrection_residue_bridge_absoluteTrace
      psi0 (m : Int) hmInt a ha A W C D hD0 hAW
  rw [hzero] at hbridge
  simpa using hbridge

end GL3LLC.StationaryAboveDepthFinal
