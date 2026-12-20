import GL3LLC.AdmissiblePairClasses
import GL3LLC.UnramifiedCubicPairing
import GL3LLC.RankThreeAdditive

/-!
# Rectification by the sign of the local permutation action

The local input is the compatibility of the compact induction parametrization
with norm twists. Neither the essentially tame Langlands correspondence nor its
rectifier theorem occurs in this construction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalPair

open LocalWeil CubicInductionConstant CubicEmbeddingRepresentation MonomialInduction
open FiniteGaloisRepresentations

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Local parametrization of compact inductions, BH05I, Prop. 2.4(3). -/
axiom naive_twist (P : Pair F) (ν : ContinuousQuasiChar F)
    (h : Admissible F P.E (P.ξ * ν.compNorm)) :
    (BH.naive F (P.change (P.ξ * ν.compNorm) h).parameter).val =
      (BH.naive F P.parameter).val.twist ν

theorem adm_twist (P : Pair F) (ν : ContinuousQuasiChar F) :
    Admissible F P.E (P.ξ * ν.compNorm) := by
  constructor
  · intro η he
    apply P.adm.1 (η / ν)
    apply ContinuousMonoidHom.ext
    intro u
    have ht := DFunLike.congr_fun he u
    change P.ξ u = η (normUnits F P.E u) / ν (normUnits F P.E u)
    exact eq_div_iff_mul_eq'.mpr ht
  · intro h
    apply P.adm.2
    intro u hu hn
    have ht := h u hu hn
    change P.ξ u * ν (normUnits F P.E u) = 1 at ht
    rwa [hn, map_one, mul_one] at ht

theorem parameter_twist (P : Pair F) (ν : ContinuousQuasiChar F)
    (h : Admissible F P.E (P.ξ * ν.compNorm)) :
    (P.change (P.ξ * ν.compNorm) h).parameter.val = P.parameter.val.twist ν := by
  change (P.change _ h).sigma.cls = P.sigma.cls.twist ν
  rw [← Weil.cls_twist, Weil.cls_eq_iff]
  obtain ⟨i⟩ := twist_induced F P.E P.ξ ν
  exact ⟨i.symm⟩

noncomputable def sign (P : Pair F) := discriminantDet F P.E

theorem sign_sq (P : Pair F) : sign P ^ 2 = 1 := by
  apply ContinuousMonoidHom.ext
  intro t
  obtain ⟨g,rfl⟩ := (reciprocity F).1 t
  have hs := permutationSign_sq (W F) (Points F P.E) g
  rw [sign_eq_lift_det, lift_apply] at hs
  rw [ContinuousMonoidHom.pow_apply]
  exact hs

theorem sign_unramified (P : Pair F) [IsGalois F P.E] : sign P = 1 :=
  discriminantDet_eq_one_of_odd F P.E (by rw [P.degree]; decide)

noncomputable def correct (P : Pair F) : Pair F :=
  P.change (P.ξ * (sign P).compNorm) (adm_twist P (sign P))

theorem correct_twist (P : Pair F) :
    (BH.naive F (correct P).parameter).val =
      (BH.naive F P.parameter).val.twist (sign P) :=
  naive_twist _ _ _

theorem scalar (P : Pair F) :
    (BH.naive F (correct P).parameter).val.Scalar P.parameter.val.det := by
  rw [correct_twist]
  obtain ⟨ω,hω,hres⟩ := BH.naive_scalar P
  have he : P.parameter.val.det = ω * sign P ^ 3 := by
    apply ContinuousMonoidHom.ext
    intro t
    obtain ⟨g,rfl⟩ := (reciprocity F).1 t
    change P.sigma.det (recMap F g) = _
    rw [← lift_apply, ← P.sigma.det_spec]
    change determinantCharacter (induced F P.E P.ξ) g = _
    rw [determinant_induced, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply,
      pow_succ, ← ContinuousMonoidHom.pow_apply, sign_sq]
    change _ = ω (recMap F g) * (1 * sign P (recMap F g))
    rw [hres, one_mul, mul_comm]
    rfl
  rw [he]
  exact AutoClass.scalar_twist hω _

end GL3LLC.RankThree.LocalPair
