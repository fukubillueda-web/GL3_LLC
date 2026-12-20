import GL3LLC.AutomorphicLargeClass
import GL3LLC.NormalizedAdditiveExistence
import GL3LLC.IwahoriQuotient

/-!
# Unramified normalization of automorphic classes

At Swan conductor prime to three the adapted cubic model gives a continuous
scalar character. An unramified twist taking a chosen cube root of its
inverse on a uniformizer kills that scalar action without changing the level.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree.AutoClass

open IwahoriNormalizer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (a : AutoClass F) (hp : ¬ 3 ∣ a.swan)
  (hchar : residueCharacteristic F = 3)

include hp hchar

theorem prime_scalar : ∃ ω : ContinuousQuasiChar F, a.Scalar ω := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨D,_,_,_,ξ,hmodel,_⟩ :=
    (CubicParameter.minimal_cubic_types F a.out.rep ψ hψ a.swan a.out.superc hchar rfl hp).1
  let ω : ContinuousQuasiChar F := ⟨ξ.toMonoidHom.comp D.scalarUnits,
    ξ.continuous.comp (Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F D.E))⟩
  refine ⟨ω, ?_⟩
  have hs := (a.out.scalar_cls ω).mpr (D.model_scalar_action ψ ξ a.out.rep hmodel)
  rwa [show a.out.cls = a from Quotient.out_eq a] at hs

theorem prime_swan_unramified (ν : ContinuousQuasiChar F)
    (hu : ∀ u ∈ unitGroup F, ν u = 1) :
    (a.twist ν).swan = a.swan := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  exact (a.prime_twist_swan hp hchar ψ hψ (LocalQuasiCharData.of_zero ν hu)).trans
    (Nat.max_zero _)

theorem prime_normalize (π : Fˣ) (hπ : ord F (π:F) = 1) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      (a.twist ν).swan = a.swan ∧ ∀ A : Auto F, A.cls = a.twist ν →
        ∀ v : A.space, A.rep (scalars F π) v = v := by
  obtain ⟨ω,hω⟩ := a.prime_scalar hp hchar
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (ω π : ℂ)⁻¹ (by decide : 0 < 3)
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)] at hz
    exact inv_ne_zero (ω π).ne_zero hz.symm
  obtain ⟨ν,hu,hv⟩ := LocalWeil.exists_unramified_value F π hπ (Units.mk0 z hn)
  refine ⟨ν,hu,a.prime_swan_unramified hp hchar ν hu,fun A hA v => ?_⟩
  have hscalar := scalar_twist hω ν
  rw [← hA] at hscalar
  have hc : ν π ^ 3 = (ω π)⁻¹ := by
    apply Units.ext
    rw [hv,Units.val_pow_eq_pow_val,Units.val_mk0,hz,Units.val_inv_eq_inv_val]
  have ht : (ω * ν ^ 3) π = 1 := by
    simp [hc]
  rw [scalars,(A.scalar_cls _).mp hscalar π v,ht,Units.val_one,one_smul]

end GL3LLC.RankThree.AutoClass
