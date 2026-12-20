import GL3LLC.LocalCyclic

/-!
# The local tame permutation of admissible pairs

Twist an admissible pair by the norm pullback of the determinant of
induction of the trivial character. The sign is independent of presentation
and unchanged by that twist. This gives an involution on the parameter
space, before any epsilon-factor computation.
-/
open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.LocalPair

open LocalWeil CubicInductionConstant MonomialInduction
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem corresponding_det (P : Pair F) (ω : ContinuousQuasiChar F)
    (hw : (BH.naive F P.parameter).val.Scalar ω) :
    P.parameter.val.det = ω * sign P := by
  have he := (BH.naive F P.parameter).val.scalar_twist hw (sign P)
  have hs := scalar P
  rw [correct_twist] at hs
  have hd := AutoClass.scalar_unique hs he
  rw [hd, show sign P ^ 3 = sign P from by
    rw [pow_succ, sign_sq]
    apply ContinuousMonoidHom.ext
    intro u
    exact one_mul (sign P u)]

theorem sign_congr (P Q : Pair F) (h : P.parameter = Q.parameter) :
    sign P = sign Q := by
  obtain ⟨ω,hw,_⟩ := BH.naive_scalar P
  have hd := corresponding_det P ω hw
  rw [h] at hd hw
  apply ContinuousMonoidHom.ext
  intro u
  have hu := DFunLike.congr_fun (hd.symm.trans (corresponding_det Q ω hw)) u
  exact mul_left_cancel (a := ω u) hu

theorem correct_parameter (P : Pair F) :
    (correct P).parameter.val = P.parameter.val.twist (sign P) :=
  parameter_twist P _ _

theorem correct_correct (P : Pair F) :
    (correct (correct P)).parameter = P.parameter := by
  apply Subtype.ext
  rw [correct_parameter, correct_parameter, WeilClass.twist_twist]
  change P.parameter.val.twist (sign P * sign P) = _
  rw [← sq, sign_sq, WeilClass.twist_one]

def representative (r : TameWeil F) := ((BH.induction_parametrization F).1 r).choose

theorem representative_eq (r : TameWeil F) : (representative r).parameter = r :=
  ((BH.induction_parametrization F).1 r).choose_spec

def rectify (r : TameWeil F) := (correct (representative r)).parameter

@[simp] theorem rectify_parameter (P : Pair F) :
    rectify P.parameter = (correct P).parameter := by
  apply Subtype.ext
  unfold rectify
  rw [correct_parameter, correct_parameter, sign_congr _ P (representative_eq _),
    representative_eq]

theorem rectify_involutive : Function.Involutive (rectify (F := F)) := by
  intro r
  obtain ⟨P,rfl⟩ := (BH.induction_parametrization F).1 r
  rw [rectify_parameter, rectify_parameter, correct_correct]

def localEquiv (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : TameWeil F ≃ TameAuto F :=
  (Function.Involutive.toPerm _ rectify_involutive).trans (BH.naive F)

theorem localEquiv_parameter (P : Pair F) :
    localEquiv F P.parameter = BH.naive F (correct P).parameter :=
  congrArg (BH.naive F) (rectify_parameter P)

theorem localEquiv_twist (P : Pair F) :
    (localEquiv F P.parameter).val = (BH.naive F P.parameter).val.twist (sign P) := by
  rw [localEquiv_parameter, correct_twist]

theorem localEquiv_unramified (P : Pair F) [IsGalois F P.E] :
    localEquiv F P.parameter = BH.naive F P.parameter := by
  apply Subtype.ext
  rw [localEquiv_twist, sign_unramified, AutoClass.twist_one]

theorem localEquiv_scalar (r : TameWeil F) : (localEquiv F r).val.Scalar r.val.det := by
  obtain ⟨P,rfl⟩ := (BH.induction_parametrization F).1 r
  rw [localEquiv_parameter]
  exact scalar P

end
end GL3LLC.RankThree.LocalPair
