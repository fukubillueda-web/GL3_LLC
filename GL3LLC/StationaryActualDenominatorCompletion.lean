import GL3LLC.StationaryNormalizedCubicFinalCompletion
import GL3LLC.CubicStationaryArithmetic
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryActualDenominatorCompletion

open GL3LLC.CubicStationaryArithmetic

/-- The actual denominator in the cubic stationary lemma. -/
def actualStationaryXnu
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    (beta : E) (c : F) : E :=
  beta + algebraMap F E c

/-- The manuscript identity v_E(beta+c)=-max(m,3d).
The two summands cannot cancel because their orders lie in distinct
congruence classes modulo three. -/
theorem actualStationaryXnu_order
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m d : Nat)
    (hprime : ¬ 3 ∣ m)
    (hram : ramificationIndex F E = 3)
    (beta : E) (c : F)
    (hbeta : ord E beta = ((-(m : Int)) : WithTop Int))
    (hc : ord F c = ((-(d : Int)) : WithTop Int)) :
    ord E (actualStationaryXnu F E beta c) =
      ((-(S m d : Int)) : WithTop Int) := by
  have hthreeNsmul (z : Int) :
      (3 : Nat) • (z : WithTop Int) = ((3 * z : Int) : WithTop Int) := by
    rw [← WithTop.coe_nsmul]
    norm_num
  have hcE :
      ord E (algebraMap F E c) =
        ((-(3 * d : Nat) : Int) : WithTop Int) := by
    rw [ord_algebraMap F E, hram, hc]
    change (3 : Nat) • (((-(d : Int)) : Int) : WithTop Int) =
      (((-(3 * d : Nat) : Int)) : WithTop Int)
    rw [hthreeNsmul]
    congr 1
    push_cast
    ring
  have hne :
      ord E beta ≠ ord E (algebraMap F E c) := by
    rw [hbeta, hcE]
    intro h
    have hz : (m : Int) = 3 * (d : Int) := by
      exact neg_injective (WithTop.coe_eq_coe.mp h)
    apply hprime
    refine ⟨d, ?_⟩
    exact_mod_cast hz
  rw [actualStationaryXnu, ord_add_eq_min E hne, hbeta, hcE]
  unfold S
  by_cases hmd : m ≤ 3 * d
  · rw [Nat.max_eq_right hmd]
    have hz : -(3 * (d : Int)) ≤ -(m : Int) := by omega
    have hle :
        (((-(3 * (d : Int)) : Int)) : WithTop Int) ≤
          (((-(m : Int) : Int)) : WithTop Int) :=
      WithTop.coe_le_coe.mpr hz
    have hle' :
        (((-(3 * d : Nat) : Int)) : WithTop Int) ≤
          -(((m : Int) : WithTop Int)) := by
      simpa using hle
    rw [min_eq_right hle']
    norm_num
  · have hdm : 3 * d ≤ m := by omega
    rw [Nat.max_eq_left hdm]
    have hz : -(m : Int) ≤ -(3 * (d : Int)) := by omega
    have hle :
        (((-(m : Int) : Int)) : WithTop Int) ≤
          (((-(3 * (d : Int)) : Int)) : WithTop Int) :=
      WithTop.coe_le_coe.mpr hz
    have hle' :
        -(((m : Int) : WithTop Int)) ≤
          (((-(3 * d : Nat) : Int)) : WithTop Int) := by
      simpa using hle
    rw [min_eq_left hle']

end GL3LLC.StationaryActualDenominatorCompletion
