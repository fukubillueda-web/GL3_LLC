import GL3LLC.ClassicalEssentiallyTame

/-!
# Admissible-pair parametrizations in degree three

The pair quotient uses field isomorphisms carrying the given character.
Weil induction and the compact-induction parametrization first take values
in the essentially tame classes. In residue characteristic different from
three these are all the classes on both sides.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem Pair.intermediate (P : Pair F) (K : IntermediateField F P.E) :
    K = ⊥ ∨ K = ⊤ :=
  (IntermediateField.isSimpleOrder_of_finrank_prime F P.E
    (P.degree.symm ▸ Nat.prime_three)).eq_bot_or_eq_top K

theorem Pair.unramified_or_totally_ramified (P : Pair F) :
    ramificationIndex F P.E = 1 ∨ residueDegree F P.E = 1 := by
  have h := P.degree.symm.trans (finrank_eq_ramificationIndex_mul_residueDegree F P.E)
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ ⟨_, h⟩ with he | he
  · exact .inl he
  · rw [he] at h
    exact .inr (by omega)

instance Pair.setoid : Setoid (Pair F) where
  r := Pair.Equivalent
  iseqv := {
    refl := fun _ => ⟨AlgEquiv.refl, fun _ => rfl⟩
    symm := by
      rintro P Q ⟨i, hi⟩
      refine ⟨i.symm, fun u => ?_⟩
      rw [← hi]
      exact congrArg Q.ξ (Units.ext (i.apply_symm_apply (u : Q.E)))
    trans := by
      rintro P Q R ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i.trans j, fun u => ?_⟩
      exact (hj (Units.map i.toAlgHom.toMonoidHom u)).trans (hi u) }

/-- Isomorphism classes of degree-three admissible pairs. -/
abbrev PairClass (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Quotient (Pair.setoid (F := F))

def Pair.cls (P : Pair F) : PairClass F := Quotient.mk _ P

theorem Pair.cls_eq_iff (P Q : Pair F) : P.cls = Q.cls ↔ P.Equivalent Q := Quotient.eq

theorem Pair.cls_surjective : Function.Surjective (Pair.cls (F := F)) := Quotient.mk_surjective

variable (F)

/-- Weil induction on isomorphism classes of admissible pairs. -/
noncomputable def pairTameWeilEquiv : PairClass F ≃ TameWeil F :=
  Equiv.ofBijective (Quotient.lift (Pair.parameter (F := F))
    (fun P Q h => ((BH.induction_parametrization F).2 P Q).mpr h)) (by
      constructor
      · intro x y h
        obtain ⟨P, rfl⟩ := Pair.cls_surjective x
        obtain ⟨Q, rfl⟩ := Pair.cls_surjective y
        exact (P.cls_eq_iff Q).mpr (((BH.induction_parametrization F).2 P Q).mp h)
      · intro r
        obtain ⟨P, hP⟩ := (BH.induction_parametrization F).1 r
        exact ⟨P.cls, hP⟩)

/-- Compact induction on isomorphism classes of admissible pairs. -/
noncomputable def pairTameAutoEquiv : PairClass F ≃ TameAuto F :=
  (pairTameWeilEquiv F).trans (BH.naive F)

@[simp] theorem pairTameWeilEquiv_cls (P : Pair F) :
    pairTameWeilEquiv F P.cls = P.parameter := rfl

@[simp] theorem pairTameAutoEquiv_cls (P : Pair F) :
    pairTameAutoEquiv F P.cls = BH.naive F P.parameter := rfl

theorem pairTameAutoEquiv_scalar (P : Pair F) :
    ∃ ω : ContinuousQuasiChar F, (pairTameAutoEquiv F P.cls).val.Scalar ω ∧
      ∀ t, ω t = P.ξ (Units.map (algebraMap F P.E).toMonoidHom t) :=
  BH.naive_scalar P

noncomputable def pairWeilEquiv (hp : residueCharacteristic F ≠ 3) :
    PairClass F ≃ WeilClass F :=
  (pairTameWeilEquiv F).trans (allWeilEquiv F hp)

noncomputable def pairAutoEquiv (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) : PairClass F ≃ AutoClass F :=
  (pairTameAutoEquiv F).trans (allAutoEquiv F ψ hψ hp)

@[simp] theorem pairWeilEquiv_cls (hp : residueCharacteristic F ≠ 3) (P : Pair F) :
    pairWeilEquiv F hp P.cls = P.sigma.cls := rfl

@[simp] theorem pairAutoEquiv_cls (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) (P : Pair F) :
    pairAutoEquiv F ψ hψ hp P.cls = (BH.naive F P.parameter).val := rfl

theorem pairAutoEquiv_scalar (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hp : residueCharacteristic F ≠ 3) (P : Pair F) :
    ∃ ω : ContinuousQuasiChar F, (pairAutoEquiv F ψ hψ hp P.cls).Scalar ω ∧
      ∀ t, ω t = P.ξ (Units.map (algebraMap F P.E).toMonoidHom t) :=
  pairTameAutoEquiv_scalar F P

end GL3LLC.RankThree
