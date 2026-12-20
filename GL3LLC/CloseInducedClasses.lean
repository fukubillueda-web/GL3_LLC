import GL3LLC.CloseRegular
import GL3LLC.CloseUnramifiedTwist

/-!
# Realizing the two classes by matched compact inductions

This realizes the isomorphism of regular classes on actual vector
spaces. The same inducing space is used over both fields, so the
actions of all corresponding scalars agree before passing to classes.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet Section17IwahoriPowers IwahoriNormalizer IwahoriUnits
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} {C : Proximity F L n}

open RankThree FiniteIrreducible Section17Supercuspidal VectorInduction

def compactAuto {π : Fˣ} {m : ℕ} (A : Irrep (Kbar π m))
    (hi : IsSupercuspidal (rep (K F) (inflate π m A))) : Auto F where
  space := space (K F) (inflate π m A)
  rep := rep (K F) (inflate π m A)
  superc := hi

theorem compactAuto_scalar_iff {π : Fˣ} {m : ℕ} (A : Irrep (Kbar π m))
    (hi : IsSupercuspidal (rep (K F) (inflate π m A))) (x : Fˣ) (z : ℂˣ) :
    (compactAuto A hi).cls.ScalarAt x z ↔
      ∀ v, inflate π m A (scalarK F x) v = (z:ℂ) • v := by
  let Λ := inflate π m A
  constructor
  · intro h v
    have he : rep (K F) Λ (scalarK F x).val (includeOne (K F) Λ v) =
        (z:ℂ) • includeOne (K F) Λ v := h _ rfl _
    apply includeOne_injective (K F) Λ
    rw [map_smul]
    exact (includeOne_comm _ Λ _ _).trans he
  · intro h B hb v
    obtain ⟨e⟩ := (Auto.cls_eq_iff _ _).mp hb
    have aux (w : space (K F) Λ) :
        rep (K F) Λ (scalars F x) w = (z:ℂ) • w := by
      apply Subtype.ext; funext g
      rw [rep_apply,show g * scalars F x = (scalarK F x).val * g from
        Units.ext (Algebra.commutes (x:F) g.val).symm,w.property.1]
      exact h _
    apply e.toLinearEquiv.injective
    rw [map_smul]
    exact (e.toIntertwiningMap.isIntertwining _ _ _ _).trans (aux (e.toLinearEquiv v))

variable (C) (m : ℕ) (hlim : m < 3*n) (hm : 0 < m)
  (A : Irrep (Kbar C.leftUnit m))

theorem paired_action {g : K F} {k : K L} (h : C.Paired g k) (v : A.space) :
    inflate C.rightUnit m (push (C.barEquiv m hlim) A) k v =
      inflate C.leftUnit m A g v := by
  change (push (C.barEquiv m hlim) A).rep (project C.rightUnit m k) v = _
  rw [← C.barEquiv_apply m hlim h,push_apply]
  rfl

theorem paired_scalarAt
    (hi : IsSupercuspidal (rep (K F) (inflate C.leftUnit m A)))
    (hi' : IsSupercuspidal (rep (K L)
      (inflate C.rightUnit m (push (C.barEquiv m hlim) A))))
    (x : Fˣ) (y : Lˣ) (z : ℂˣ) (h : C.Rel x y) :
    (compactAuto A hi).cls.ScalarAt x z ↔
      (compactAuto (push (C.barEquiv m hlim) A) hi').cls.ScalarAt y z := by
  rw [compactAuto_scalar_iff,compactAuto_scalar_iff]
  refine forall_congr' fun v => ?_
  rw [C.paired_action m hlim A (paired_scalar h)]
  rfl

variable (θ : FiniteAddChar (ResidueField F)) (θ' : FiniteAddChar (ResidueField L))
  (ht : θ ≠ 1) (ht' : θ' ≠ 1) [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]
  (hp : ¬ 3 ∣ m)

theorem realize_normalized (a : NormalizedAuto C.leftUnit m) :
    ∃ (A : Irrep (Kbar C.leftUnit m))
      (hi : IsSupercuspidal (rep (K F) (inflate C.leftUnit m A)))
      (hi' : IsSupercuspidal (rep (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A)))),
      a.val = (compactAuto A hi).cls ∧
      (C.normalizedInductionEquiv m hlim hm θ θ' ht ht' hp a).val =
        (compactAuto (push (C.barEquiv m hlim) A) hi').cls ∧
      Regular (Hbar C.leftUnit m hm) (regularChars C.leftUnit C.ord_leftUnit m hm θ) A.cls ∧
      Regular (Hbar C.rightUnit m hm) (regularChars C.rightUnit C.ord_rightUnit m hm θ')
        (push (C.barEquiv m hlim) A).cls := by
  let e := IwahoriNormalizer.regularEquiv C.leftUnit C.ord_leftUnit m hm hp θ ht
  let c := e.symm a
  let d := C.regularClassEquiv m hlim hm θ θ' ht ht' c
  let T := c.val.out
  let T' := push (C.barEquiv m hlim) T
  have hT : T.cls = c.val := Quotient.out_eq _
  have hT' : T'.cls = d.val := (C.regularClassEquiv_cls m hlim hm θ θ' ht ht' c T hT).symm
  have hr := out_regular C.leftUnit C.ord_leftUnit m hm θ c
  have hr' : Regular (Hbar C.rightUnit m hm) (regularChars C.rightUnit C.ord_rightUnit m hm θ')
      T'.cls := hT'.symm ▸ d.property
  have hi := regular_supercuspidal C.leftUnit C.ord_leftUnit m hm hp θ ht T hr
  have hi' := regular_supercuspidal C.rightUnit C.ord_rightUnit m hm hp θ' ht' T' hr'
  refine ⟨T,hi,hi',?_,?_,hr,hr'⟩
  · exact congrArg (fun x : NormalizedAuto C.leftUnit m => x.val) (e.apply_symm_apply a).symm
  · change (inducedAuto C.rightUnit C.ord_rightUnit m hm hp θ' ht' d).cls = _
    exact (Auto.cls_eq_iff _ _).mpr
      (induction_congr C.rightUnit m d.val.out T' ((Quotient.out_eq _).trans hT'.symm))

end
end GL3LLC.CloseFields.Proximity
