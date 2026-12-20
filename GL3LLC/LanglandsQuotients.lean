import GL3LLC.NormalizedSegments
import GL3LLC.SteinbergSpace

/-!
# The normalized Langlands-quotient prescription in dimension three

Every relation below is on a class of actual irreducible representations.
The two parabolics with a rank-two block use either a supercuspidal or
the determinant twist of the Steinberg representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def stTwo (χ : ContinuousQuasiChar F) :
    Representation ℂ (RankTwo.Group2 F) (Steinberg.space F 2) :=
  RankTwo.twistRep (V := Steinberg.space F 2) (Steinberg.rep F 2) χ

theorem stTwo_scalar (χ : ContinuousQuasiChar F) : ScalarTwo (stTwo χ) (χ ^ 2) := by
  intro t v
  have hd : Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (RankTwo.Mat F)).toMonoidHom t) = t ^ 2 := by
    apply Units.ext
    change Matrix.det (algebraMap F (RankTwo.Mat F) (t : F)) = ↑(t ^ 2)
    simp [Algebra.algebraMap_eq_smul_one]
  rw [stTwo, RankTwo.twistRep_apply, Steinberg.scalar, hd, map_pow, ContinuousMonoidHom.pow_apply]

def IsSteinberg (a : IrrClass F) : Prop :=
  ∃ A : Irr F, A.cls = a ∧ Nonempty (Representation.Equiv (Steinberg.rep F 3) A.rep)

theorem IsSteinberg.scalar {a : IrrClass F} (h : IsSteinberg a) : a.Scalar 1 := by
  obtain ⟨A,rfl,⟨T⟩⟩ := h
  apply (A.scalar_cls 1).mpr
  intro t v
  obtain ⟨w,rfl⟩ := T.toLinearEquiv.surjective v
  have he : T.toLinearEquiv (Steinberg.rep F 3
      (Units.map (algebraMap F (Mat F)).toMonoidHom t) w) =
      A.rep (Units.map (algebraMap F (Mat F)).toMonoidHom t) (T.toLinearEquiv w) :=
    Representation.IntertwiningMap.isIntertwining _ _ T.toIntertwiningMap _ w
  rw [← he,Steinberg.scalar]
  simp

/-- All possible ordered standard modules in degree three. The order
condition on the real exponents is imposed by the classification theorem. -/
inductive QuotientOf : List (ABlock F) → IrrClass F → Prop where
  | super (a : RankThree.AutoClass F) : QuotientOf [.three a] (ofSuper a)
  | steinberg {a : IrrClass F} (h : IsSteinberg a) (χ : ContinuousQuasiChar F) :
      QuotientOf [.line χ 2] (a.twist χ)
  | borel {a : IrrClass F} {χ η ξ : ContinuousQuasiChar F}
      (h : IndQuotient Full.borel (chars χ η ξ) a) :
      QuotientOf [.line χ 0,.line η 0,.line ξ 0] a
  | twoFirst (A : RankTwo.Auto F) {a : IrrClass F} {χ : ContinuousQuasiChar F}
      (h : IndQuotient upper21 (pair21 A.rep χ) a) :
      QuotientOf [.two A.cls,.line χ 0] a
  | twoLast (A : RankTwo.Auto F) {a : IrrClass F} {χ : ContinuousQuasiChar F}
      (h : IndQuotient upper12 (pair12 χ A.rep) a) :
      QuotientOf [.line χ 0,.two A.cls] a
  | stFirst {a : IrrClass F} {χ η : ContinuousQuasiChar F}
      (h : IndQuotient upper21 (pair21 (stTwo χ) η) a) :
      QuotientOf [.line χ 1,.line η 0] a
  | stLast {a : IrrClass F} {χ η : ContinuousQuasiChar F}
      (h : IndQuotient upper12 (pair12 η (stTwo χ)) a) :
      QuotientOf [.line η 0,.line χ 1] a

variable {a : IrrClass F} {l : List (ABlock F)}

theorem QuotientOf.twist (h : QuotientOf l a) (ν : ContinuousQuasiChar F) :
    QuotientOf (l.map (fun b => b.twist ν)) (a.twist ν) := by
  cases h with
  | super b => rw [← ofSuper_twist]; exact .super (b.twist ν)
  | steinberg h χ => rw [IrrClass.twist_twist]; exact .steinberg h (χ * ν)
  | borel h => exact .borel (chars_twist h ν)
  | twoFirst A h => exact .twoFirst (A.twist ν) (pair21_twist h ν)
  | twoLast A h => exact .twoLast (A.twist ν) (pair12_twist h ν)
  | stFirst h =>
    have ht := pair21_twist h ν
    rw [stTwo,RankTwo.twistRep_mul] at ht
    exact .stFirst ht
  | stLast h =>
    have ht := pair12_twist h ν
    rw [stTwo,RankTwo.twistRep_mul] at ht
    exact .stLast ht

theorem QuotientOf.scalar (h : QuotientOf l a) :
    a.Scalar ((l : Multiset (ABlock F)).map ABlock.omega).prod := by
  cases h with
  | super b =>
    rw [ofSuper_scalar]
    simpa using (show b.Scalar (ABlock.omega (.three b)) from ABlock.omega_spec (.three b))
  | steinberg h χ =>
    have ht := IrrClass.scalar_twist h.scalar χ
    simp only [Multiset.coe_singleton,Multiset.map_singleton,Multiset.prod_singleton,omega_line]
    convert ht using 1
    exact (one_mul (χ ^ 3)).symm
  | borel h => simpa [mul_assoc] using chars_scalar h
  | twoFirst A h =>
    have hA : ScalarTwo A.rep (ABlock.omega (.two A.cls)) :=
      (A.scalar_cls _).mp (ABlock.omega_spec (.two A.cls))
    simpa using pair21_scalar h hA
  | twoLast A h =>
    have hA : ScalarTwo A.rep (ABlock.omega (.two A.cls)) :=
      (A.scalar_cls _).mp (ABlock.omega_spec (.two A.cls))
    simpa using pair12_scalar h hA
  | stFirst h => simpa using pair21_scalar h (stTwo_scalar _)
  | stLast h => simpa using pair12_scalar h (stTwo_scalar _)

end
end GL3LLC.Full
