import GL3LLC.RankThreeTwists
import GL3LLC.UnramifiedCubicOrbit
import GL3LLC.HighTwistRestriction

/-!
# Scalar actions, determinant and factors on actual isomorphism classes

For the standard automorphic factor we use only the classical
well-definedness on equivalence classes. The dependence on the
representative of each Swan conductor is eliminated by comparing powers.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory GodementJacquet LocalWeil Section17ClassicalDepth
open CubicInductionConstant

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Godement–Jacquet, Theorem 3.3, as in Jiang–Luo §2.2, pp. 9–10,
notation immediately before (2.8) and Theorem 2.4(3). The standard
factor is attached to the equivalence class. For a supercuspidal in
rank three both standard L-factors are one (Goldfeld–Jacquet §2.3).
https://arxiv.org/pdf/2108.03566
https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf -/
axiom GodementJacquet.epsilon_iso (A B : RankThree.Auto F)
    (e : Representation.Equiv A.rep B.rep)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (s : ℂ) :
    GodementJacquet.epsilon F A.rep ψ s = GodementJacquet.epsilon F B.rep ψ s

namespace RankThree

noncomputable section

/-- Action of scalar matrices through the specified quasi-character. -/
def Auto.Scalar (A : Auto F) (ω : ContinuousQuasiChar F) : Prop :=
  ∀ (t : Fˣ) (v : A.space), A.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom t) v =
    (ω t : ℂ) • v

theorem Auto.scalar_iso {A B : Auto F} (e : Representation.Equiv A.rep B.rep)
    {ω : ContinuousQuasiChar F} (h : A.Scalar ω) : B.Scalar ω := by
  intro t v
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective v
  have he : e.toLinearEquiv (A.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom t) w) =
      B.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom t) (e.toLinearEquiv w) :=
    Representation.IntertwiningMap.isIntertwining A.rep B.rep e.toIntertwiningMap _ w
  rw [← he, h t, map_smul]

def AutoClass.Scalar (a : AutoClass F) (ω : ContinuousQuasiChar F) : Prop :=
  Quotient.lift (s := Auto.setoid (F := F)) (fun A : Auto F => A.Scalar ω)
    (fun A B ⟨e⟩ => propext ⟨Auto.scalar_iso (A := A) (B := B) e,
      Auto.scalar_iso (A := B) (B := A) e.symm⟩) a

theorem Auto.scalar_cls (A : Auto F) (ω : ContinuousQuasiChar F) :
    A.cls.Scalar ω ↔ A.Scalar ω := Iff.rfl

theorem AutoClass.scalar_twist {a : AutoClass F} {ω : ContinuousQuasiChar F}
    (h : a.Scalar ω) (ν : ContinuousQuasiChar F) :
    (a.twist ν).Scalar (ω * ν ^ 3) := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  change A.Scalar ω at h
  change (A.twist ν).Scalar _
  unfold Auto.twist Auto.Scalar
  dsimp only
  intro t v
  have hd : Matrix.GeneralLinearGroup.det
      (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom t) = t ^ 3 := by
    apply Units.ext
    change Matrix.det (algebraMap F (GodementJacquet.Mat F) (t:F)) = ↑(t ^ 3)
    simp [Algebra.algebraMap_eq_smul_one]
  rw [twist_apply, hd, h t, map_pow, smul_smul, mul_comm]
  simp [pow_succ]

def Weil.det (R : Weil F) : ContinuousQuasiChar F :=
  (determinant_lift F R.rep R.sm).choose

theorem Weil.det_spec (R : Weil F) : determinantCharacter R.rep = lift F R.det :=
  (determinant_lift F R.rep R.sm).choose_spec

theorem Weil.det_iso (R S : Weil F) (i : R.rep ≅ S.rep) : R.det = S.det := by
  apply lift_injective F
  rw [← R.det_spec, ← S.det_spec]
  symm
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (S.rep.ρ g) = LinearMap.det (R.rep.ρ g)
  rw [FDRep.Iso.conj_ρ i]
  exact LinearMap.det_conj _ (FDRep.isoToLinearEquiv i)

def WeilClass.det : WeilClass F → ContinuousQuasiChar F :=
  Quotient.lift Weil.det (fun R S ⟨i⟩ => R.det_iso S i)

theorem Weil.det_cls (R : Weil F) : R.cls.det = R.det := rfl

theorem WeilClass.det_twist (r : WeilClass F) (ν : ContinuousQuasiChar F) :
    (r.twist ν).det = r.det * ν ^ 3 := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  rw [← Weil.cls_twist, Weil.det_cls, Weil.det_cls]
  apply lift_injective F
  rw [← Weil.det_spec, lift_mul, ← Weil.det_spec]
  change determinantCharacter (MonomialInduction.twist R.rep (lift F ν)) = _
  rw [MonomialInduction.determinantCharacter_twist, R.dim]
  congr 1
  ext g
  simp [pow_succ]

def AutoClass.eps (a : AutoClass F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  GodementJacquet.epsilon F a.out.rep ψ s

def WeilClass.eps (r : WeilClass F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  Quotient.lift (s := Weil.setoid (F := F)) (fun R : Weil F => LocalWeil.epsilon F R.rep ψ s)
    (fun R S ⟨i⟩ => LocalWeil.epsilon_iso F _ _ R.sm S.sm i ψ s) r

def AutoClass.swan (a : AutoClass F) : ℕ := swanConductor F a.out.rep

def WeilClass.swan (r : WeilClass F) : ℕ := LocalWeil.swan F r.out.rep

theorem Weil.eps_cls (R : Weil F) (ψ : LocalAddCharData F) (s : ℂ) :
    R.cls.eps ψ s = LocalWeil.epsilon F R.rep ψ s := rfl

theorem Weil.swan_cls (R : Weil F) (ψ : LocalAddCharData F) :
    R.cls.swan = LocalWeil.swan F R.rep := by
  obtain ⟨i⟩ := (Weil.cls_eq_iff R.cls.out R).mp (Quotient.out_eq _)
  exact swan_iso F ψ _ _ R.cls.out.sm R.sm R.cls.out.irr i
    (by rw [R.cls.out.dim]; decide)

theorem Auto.eps_cls (A : Auto F) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (s : ℂ) :
    A.cls.eps ψ s = GodementJacquet.epsilon F A.rep ψ s := by
  obtain ⟨i⟩ := (Auto.cls_eq_iff A.cls.out A).mp (Quotient.out_eq _)
  exact GodementJacquet.epsilon_iso _ _ i ψ hψ s

theorem Auto.swan_cls (A : Auto F) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) : A.cls.swan = swanConductor F A.rep := by
  have he := EpsilonPower.exponent_recovery F
    (m := (A.cls.swan : ℤ)) (n := (swanConductor F A.rep : ℤ))
    (GodementJacquet.central F A.cls.out.rep ψ).ne_zero
    (b := (GodementJacquet.central F A.rep ψ : ℂ)) (A.eps_cls ψ hψ)
  exact_mod_cast he

end
end RankThree
end GL3LLC
