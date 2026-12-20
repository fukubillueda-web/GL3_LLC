import GL3LLC.RankThreeFactors
import GL3LLC.WeilConductorLowering
import GL3LLC.MixedMatching

/-!
# The matching relation of the introduction

Both variables range over isomorphism classes of actual representations.
The determinant, scalar action and twisted standard factors used here
are the ones on those representations.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil GodementJacquet CubicInductionConstant Section17ClassicalDepth
open Section17AutomorphicLoweringActual Section17ActualSelfTwists

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Equation (combined-matching), with the determinant viewed via reciprocity. -/
def Match (ψ : LocalAddCharData F) (a : AutoClass F) (r : WeilClass F) : Prop :=
  a.Scalar r.det ∧ ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
    (r.twist ν).eps ψ s = (a.twist ν).eps ψ s

variable {ψ : LocalAddCharData F} {a b : AutoClass F} {r : WeilClass F}

theorem Match.twist (h : Match ψ a r) (ν : ContinuousQuasiChar F) :
    Match ψ (a.twist ν) (r.twist ν) := by
  constructor
  · rw [WeilClass.det_twist]
    exact AutoClass.scalar_twist h.1 ν
  · intro η s
    rw [WeilClass.twist_twist, AutoClass.twist_twist]
    exact h.2 _ s

theorem match_twist_iff (ν : ContinuousQuasiChar F) :
    Match ψ (a.twist ν) (r.twist ν) ↔ Match ψ a r := by
  constructor
  · intro h
    simpa only [WeilClass.twist_cancel, AutoClass.twist_cancel] using (h.twist (ν⁻¹))
  · exact fun h => h.twist ν

theorem Match.eps (h : Match ψ a r) (s : ℂ) : r.eps ψ s = a.eps ψ s := by
  simpa only [WeilClass.twist_one, AutoClass.twist_one] using h.2 1 s

theorem Match.swan (h : Match ψ a r) (hψ : ψ.conductor = -1) :
    r.swan = a.swan := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  have he := artin_of_power F R.rep ψ hψ
    (GodementJacquet.central F a.out.rep ψ : ℂ) a.swan h.eps
  rw [R.swan_cls ψ, swan_of_irreducible F _ R.irr (by rw [R.dim]; decide),
    he, Nat.add_sub_cancel]

theorem Match.twisted_swan (h : Match ψ a r) (hψ : ψ.conductor = -1)
    (ν : ContinuousQuasiChar F) : (r.twist ν).swan = (a.twist ν).swan :=
  (h.twist ν).swan hψ

/-- Direct use of Henniart's theorem on two representatives, with their
common scalar action supplied by the same Weil determinant. -/
theorem Match.unique_auto (h : Match ψ a r) (k : Match ψ b r)
    (hψ : ψ.conductor = -1) : a = b := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨B,rfl⟩ := Auto.cls_surjective b
  apply (A.cls_eq_iff B).mpr
  apply local_converse F _ _ A.superc B.superc ψ hψ r.det.toMonoidHom h.1 k.1
  intro ν s
  have he := (h.2 ν s).symm.trans (k.2 ν s)
  rw [← Auto.cls_twist, ← Auto.cls_twist, Auto.eps_cls _ ψ hψ,
    Auto.eps_cls _ ψ hψ] at he
  exact he

theorem match_cls (hψ : ψ.conductor = -1) (A : Auto F) (R : Weil F) :
    Match ψ A.cls R.cls ↔
      ∃ ω : ContinuousQuasiChar F, (∀ g, determinantCharacter R.rep g = ω (recMap F g)) ∧
        A.Scalar ω ∧ ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
          LocalWeil.epsilon F (MonomialInduction.twist R.rep (lift F ν)) ψ s =
            GodementJacquet.epsilon F (GodementJacquet.twist F A.rep ν) ψ s := by
  constructor
  · intro h
    refine ⟨R.det, fun g => DFunLike.congr_fun R.det_spec g, h.1, fun ν s => ?_⟩
    have he := h.2 ν s
    rw [← Auto.cls_twist, Auto.eps_cls _ ψ hψ] at he
    exact he
  · rintro ⟨ω,hd,hω,he⟩
    constructor
    · have h : R.cls.det = ω :=
        lift_injective F (R.det_spec.symm.trans (MonoidHom.ext hd))
      rw [h]
      exact hω
    · intro ν s
      rw [← Auto.cls_twist, Auto.eps_cls _ ψ hψ]
      exact he ν s

theorem AutoClass.lower (a : AutoClass F) (hψ : ψ.conductor = -1)
    (h : a.number ≠ 3) :
    ∃ ν : ContinuousQuasiChar F, 0 < (a.twist ν).swan ∧ ¬ 3 ∣ (a.twist ν).swan := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨π,hπ⟩ := exists_ord_eq F 1
  obtain ⟨χ,_,_,hχ,_⟩ := exists_prime_to_three_swan_twist F A.rep A.superc ψ.character
    (hψ ▸ ψ.isConductor) π hπ h
  refine ⟨χ⁻¹,?_⟩
  rw [← Auto.cls_twist, Auto.swan_cls _ ψ hψ]
  change PrimeToThreePositive (swanConductor F
    (Section17IwahoriFixedVector.inverseDeterminantTwist A.rep χ⁻¹⁻¹))
  rw [show χ⁻¹⁻¹ = χ by ext; simp]
  exact hχ

variable [CharP (ResidueField F) 3]

theorem WeilClass.lower (r : WeilClass F) (hψ : ψ.conductor = -1)
    (h : r.number ≠ 3) :
    ∃ ν : ContinuousQuasiChar F, 0 < (r.twist ν).swan ∧ ¬ 3 ∣ (r.twist ν).swan := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  obtain ⟨χ,_,_,_,_,hpos,hcop,_⟩ := weil_conductor_lowering F R.rep R.sm R.irr R.dim ψ hψ h
  refine ⟨χ,?_⟩
  rw [← Weil.cls_twist, Weil.swan_cls _ ψ]
  exact ⟨hpos,hcop⟩

theorem mixed_prime [CharZero F] (a : AutoClass F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ) (hp : ¬ 3 ∣ a.swan) :
    ∃ r : WeilClass F, Match ψ a r := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨R,ω,hd,hs,hi,_,_,hd',hω,he⟩ := CubicParameter.mixed_all_minimal ψ hψ hψ₀ hp
    A.rep A.superc (A.swan_cls ψ hψ).symm
  let S : Weil F := ⟨R,hd,hs,hi⟩
  exact ⟨S.cls,(match_cls hψ A S).mpr ⟨ω,hd',hω,he⟩⟩

theorem mixed_ramified [CharZero F] (a : AutoClass F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ) (h : a.number ≠ 3) :
    ∃ r : WeilClass F, Match ψ a r := by
  obtain ⟨ν,_,hp⟩ := a.lower hψ h
  obtain ⟨r,hr⟩ := mixed_prime _ hψ hψ₀ hp
  exact ⟨r.twist ν⁻¹,by simpa only [AutoClass.twist_cancel] using hr.twist ν⁻¹⟩

end GL3LLC.RankThree
