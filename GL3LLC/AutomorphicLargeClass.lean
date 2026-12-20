import GL3LLC.AutomorphicLargeTwist
import GL3LLC.MinimalCubicTypes
import GL3LLC.RankThreePrime

/-!
# Twists of automorphic classes at prime-to-three Swan conductor

An adapted cubic presentation computes every twisted Swan conductor.
For large twists its epsilon formula depends only on the scalar action
of the automorphic class and the factor of the twisting character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.AutoClass

open IwahoriDeterminantPhase

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (a : AutoClass F) (ω : ContinuousQuasiChar F)
  (hω : a.Scalar ω) (hp : ¬ 3 ∣ a.swan) (hchar : residueCharacteristic F = 3)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (ν : LocalQuasiCharData F)

include hp hchar hψ in
theorem prime_twist_swan :
    (a.twist ν.character).swan = max a.swan (3*(ν.conductor-1)) := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨D,_,_,_,ξ,⟨_,I,χ,htype,hind⟩,_⟩ :=
    (CubicParameter.minimal_cubic_types F A.rep ψ hψ A.cls.swan A.superc hchar
      (A.swan_cls ψ hψ).symm hp).1
  have hm : 0 < A.cls.swan := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  rw [← Auto.cls_twist, Auto.swan_cls _ ψ hψ]
  exact (AutomorphicCubic.all_automorphic_twists F D.E D.degree D.res D.pi D.uniformizer
    ψ hψ A.cls.swan hm D.β D.order ξ I χ htype A.rep hind ν hchar hp).1

include hω hp hchar hψ in
theorem large_twist_eps (hhi : 2*a.swan < 3*(ν.conductor-1))
    (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F)) (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    (a.twist ν.character).eps ψ s =
      (ω c : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨D,_,_,_,ξ,hmodel,_⟩ :=
    (CubicParameter.minimal_cubic_types F A.rep ψ hψ A.cls.swan A.superc hchar
      (A.swan_cls ψ hψ).symm hp).1
  have he : (ω c : ℂ) = (ξ (D.scalarUnits c) : ℂ) := by
    letI := PlaneEigenvector.nontrivial_of_irreducible A.rep A.superc.irreducible
    obtain ⟨v,hv⟩ := exists_ne (0 : A.space)
    apply smul_left_injective ℂ hv
    exact ((A.scalar_cls ω).mp hω c v).symm.trans (D.model_scalar_action ψ ξ A.rep hmodel c v)
  rw [← Auto.cls_twist, Auto.eps_cls _ ψ hψ, he]
  exact D.large_automorphic_at ψ hψ hchar hp A.rep ξ hmodel ν hhi c hc Γ s

end GL3LLC.RankThree.AutoClass
