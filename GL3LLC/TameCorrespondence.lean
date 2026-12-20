import GL3LLC.ClassicalEssentiallyTame
import GL3LLC.StandardWeilL

/-!
# The essentially tame matching theorem and the rectifier on scalars

The restriction of the rectifier follows from the two scalar-action
identities. The matching graph follows from preservation of the untwisted
factor, twist compatibility and the local converse theorem.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil CubicInductionConstant

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Standard Godement–Jacquet L-function of the supercuspidal class. -/
axiom AutoClass.standardL (a : AutoClass F) (s : ℂ) : ℂ

/-- Godement–Jacquet, supercuspidal case in rank greater than one,
as in Goldfeld–Jacquet §2.3, p. 8.
https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf -/
axiom AutoClass.standardL_eq_one (a : AutoClass F) (s : ℂ) : a.standardL s = 1

theorem standardL_twist (a : AutoClass F) (r : WeilClass F)
    (ν : ContinuousQuasiChar F) (Φ : W F) (s : ℂ) :
    (a.twist ν).standardL s = 1 ∧ (r.twist ν).standardL Φ s = 1 :=
  ⟨AutoClass.standardL_eq_one _ s,r.standardL_twist ν Φ s⟩

theorem AutoClass.scalar_unique {a : AutoClass F} {ω ω' : ContinuousQuasiChar F}
    (h : a.Scalar ω) (h' : a.Scalar ω') : ω = ω' := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  letI := PlaneEigenvector.nontrivial_of_irreducible A.rep A.superc.irreducible
  obtain ⟨v,hv⟩ := exists_ne (0 : A.space)
  apply ContinuousMonoidHom.ext
  intro t
  apply Units.ext
  apply smul_left_injective ℂ hv
  exact ((A.scalar_cls ω).mp h t v).symm.trans ((A.scalar_cls ω').mp h' t v)

/-- The tame correction on base scalars is the discriminant character,
also for non-Galois admissible pairs. -/
theorem Pair.rectifier (P : Pair F) :
    ∃ μ : ContinuousQuasiChar P.E, μ^4 = 1 ∧ (∀ u ∈ unitFiltration P.E 1, μ u = 1) ∧
      (∀ t : Fˣ, μ (Units.map (algebraMap F P.E).toMonoidHom t) = discriminantDet F P.E t) ∧
      ∃ h : Admissible F P.E (μ * P.ξ),
        BH.correspondence F P.parameter = BH.naive F (P.change (μ * P.ξ) h).parameter := by
  obtain ⟨μ,hμ,hu,h,he⟩ := BH.rectifier P
  refine ⟨μ,hμ,hu,?_,h,he⟩
  have hs := BH.scalar P.parameter
  rw [he] at hs
  obtain ⟨ω,hω,hres⟩ := BH.naive_scalar (P.change (μ * P.ξ) h)
  have hd : ω = P.sigma.det := AutoClass.scalar_unique hω hs
  intro t
  obtain ⟨g,rfl⟩ := (reciprocity F).1 t
  have ht := hres (recMap F g)
  rw [hd, ← lift_apply, ← P.sigma.det_spec] at ht
  change determinantCharacter (induced F P.E P.ξ) g =
    (μ * P.ξ) (Units.map (algebraMap F P.E).toMonoidHom (recMap F g)) at ht
  rw [determinant_induced] at ht
  exact mul_right_cancel ht.symm

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ

theorem tame_matching (r : TameWeil F) :
    Match ψ (BH.correspondence F r).val r.val := by
  refine ⟨BH.scalar r, fun ν s => ?_⟩
  let t : TameWeil F := ⟨r.val.twist ν, by rw [WeilClass.number_twist]; exact r.property⟩
  have he := BH.epsilon t ψ hψ s
  rw [BH.twist r ν t rfl] at he
  exact he

theorem tame_match_iff (a : AutoClass F) (r : TameWeil F) :
    Match ψ a r.val ↔ a = (BH.correspondence F r).val := by
  have h := tame_matching ψ hψ r
  exact ⟨fun k => k.unique_auto h hψ, fun e => e.symm ▸ h⟩

/-- The prime-to-residue-characteristic case of the supercuspidal
correspondence. The bijection is oriented from Weil to automorphic. -/
theorem prime_to_three_supercuspidal (hp : residueCharacteristic F ≠ 3) :
    ∃ e : WeilClass F ≃ AutoClass F,
      (∀ r a, Match ψ a r ↔ e r = a) ∧
      (∀ r ν, e (r.twist ν) = (e r).twist ν) ∧
      ∀ r ν Φ s, ((e r).twist ν).standardL s = 1 ∧ (r.twist ν).standardL Φ s = 1 := by
  let e := (allWeilEquiv F hp).symm.trans
    ((BH.correspondence F).trans (allAutoEquiv F ψ hψ hp))
  have he (r : WeilClass F) (a : AutoClass F) : Match ψ a r ↔ e r = a :=
    (tame_match_iff ψ hψ a ⟨r,r.tame hp⟩).trans eq_comm
  refine ⟨e,he,fun r ν => ?_,fun r => standardL_twist (e r) r⟩
  exact (he _ _).mp (((he r (e r)).mpr rfl).twist ν)

end GL3LLC.RankThree
