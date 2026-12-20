import GL3LLC.FourierTwistCoefficient
import GL3LLC.FourierWittBaseChange
import GL3LLC.WittDeformationTerm

/-!
# A common twist linearizer for all residue extensions

A polar representative of the twisting character is chosen just once.
The logarithmic differential, its order and the quadratic character
rule are preserved by every extension of the constant field.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open WittPolar

variable {k K : Type} [Field k] [Finite k] [CharP k 3]
  [Field K] [Finite K] [CharP K 3] {n : ℕ}

theorem linearizes_baseChange (ν : ContinuousQuasiChar k⸨X⸩) (a : WittPolar.Vector k n)
    (ha : Standard a) (hr : Represents a ν) (f : k →+* K) :
    CubicWeil.Linearizes K⸨X⸩ (laurentPsi K)
      (canonicalLocalQuasiCharData _ (baseChange f ν))
      (WittLift.map f (twistCoefficient ν a)) := by
  rw [← twistCoefficient_map ν a f _ (baseChange_sw f ν)]
  refine linearizes_of_fil _ _ ?_ (hr.baseChange f) ?_
  · rw [baseChange_sw]
    exact Fil.map ((fil_iff_weight_le _ a).mpr (hr.weight_eq ha).le) f
  rw [baseChange_sw, ← relativeD_eq_D, relativeD_map, relativeD_eq_D]
  intro hd
  exact (LaurentConstants.Extension.ord_algebraMap_apply f (D a)).trans
    (ord_D a _ ha (hr.weight_eq ha).symm hd)

/-- In particular, a single Laurent scalar works for every closed point. -/
theorem exists_family_linearizer (ν : ContinuousQuasiChar k⸨X⸩) :
    ∃ c : k⸨X⸩,
      CubicWeil.Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData _ ν) c ∧
      ∀ (L : Type) [Field L] [Finite L] [CharP L 3] (f : k →+* L),
        CubicWeil.Linearizes L⸨X⸩ (laurentPsi L) (canonicalLocalQuasiCharData _ (baseChange f ν))
          (WittLift.map f c) := by
  obtain ⟨a,⟨ha,_,hr⟩,_⟩ := standard_representative ν
  exact ⟨twistCoefficient ν a, linearizes_of_standard ν a ha hr,
    fun _ _ _ _ f => linearizes_baseChange ν a ha hr f⟩

end GL3LLC.Fourier
