import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.KummerExtension
import GL3LLC.ManuscriptAudit

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields
namespace GL3LLC.Fourier.TamePower.Manuscript
open Polynomial LaurentConstants

variable (k : Type) [Field k] [CharP k 3] [Finite k]

/-- Since 13 divides 27 − 1, adjoining the cubic constant field supplies
all thirteenth roots of unity, even if the ground field already had them. -/
theorem roots_in_cubic_constants :
    ∃ ζ : FiniteField.Extension k 3 3, IsPrimitiveRoot ζ 13 := by
  letI := ZMod.algebra k 3
  have h : 13 ∣ Nat.card (FiniteField.Extension k 3 3)ˣ := by
    rw [Nat.card_units, FiniteField.natCard_extension, ← FiniteField.pow_finrank_eq_natCard 3 k,
      ← pow_mul, mul_comm, pow_mul]
    exact dvd_trans (by decide : 13 ∣ 3^3 - 1) (Nat.sub_one_dvd_pow_sub_one _ _)
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨ζ,hζ⟩ := exists_prime_orderOf_dvd_card' 13 h
  exact ⟨ζ, IsPrimitiveRoot.coe_units_iff.mpr (by rw [← hζ]; exact IsPrimitiveRoot.orderOf ζ)⟩

/-- The cover t = u¹³ splits over k₃((u)). The explicit extension has
degree 39 and need not be the minimal splitting field. -/
theorem splitting_degree_dvd :
    Module.finrank k⸨X⸩ (X^13 - C (parameterUnit k : k⸨X⸩)).SplittingField ∣ 39 := by
  let K := FiniteField.Extension k 3 3
  let f := algebraMap k K
  letI : Algebra k⸨X⸩ K⸨X⸩ := (WittLift.map f).toAlgebra
  have dc : Module.finrank k⸨X⸩ K⸨X⸩ = 3 :=
    (Extension.degree f).trans (constDegree_algebraMap.trans (FiniteField.finrank_extension k 3 3))
  let E := FieldExt K 13 (Nat.succ_pos 12)
  letI : Algebra k⸨X⸩ E := ((algebraMap K⸨X⸩ E).comp (algebraMap k⸨X⸩ K⸨X⸩)).toAlgebra
  letI : IsScalarTower k⸨X⸩ K⸨X⸩ E := IsScalarTower.of_algebraMap_eq' rfl
  have d : Module.finrank k⸨X⸩ E = 39 := by
    rw [← Module.finrank_mul_finrank k⸨X⸩ K⸨X⸩ E, dc]
    exact congrArg (3 * ·) (degree K 13 (Nat.succ_pos 12))
  obtain ⟨ζ,hζ⟩ := roots_in_cubic_constants k
  let j : K →+* E := (algebraMap K⸨X⸩ E).comp HahnSeries.C
  let p := X^13 - C (parameterUnit k : k⸨X⸩)
  have hs : (p.map (algebraMap k⸨X⸩ E)).Splits := by
    dsimp only [p]
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    apply X_pow_sub_C_splits_of_isPrimitiveRoot (hζ.map_of_injective j.injective)
      (α := (uniformizer K 13 (Nat.succ_pos 12) : E))
    rw [param_power, IsScalarTower.algebraMap_apply k⸨X⸩ K⸨X⸩ E, parameterUnit_val K]
    exact congrArg (algebraMap K⸨X⸩ E) (show HahnSeries.single (1:ℤ) (1:K) = WittLift.map f (HahnSeries.single 1 1) by
      rw [LaurentConstants.map_single,map_one f])
  let i := SplittingField.lift p hs
  letI := i.toAlgebra
  letI : IsScalarTower k⸨X⸩ p.SplittingField E := IsScalarTower.of_algebraMap_eq fun x =>
    (i.commutes x).symm
  exact ⟨_,d.symm.trans (Module.finrank_mul_finrank k⸨X⸩ p.SplittingField E).symm⟩

open LaurentEmbedding in
theorem exists_odd_galois :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k⸨X⸩ L) (_ : Module.Finite k⸨X⸩ L)
      (_ : IsGalois k⸨X⸩ L),
      Odd (Module.finrank k⸨X⸩ L) ∧ Nonempty (FieldExt k 13 (by decide) →ₐ[k⸨X⸩] L) := by
  let t : k⸨X⸩ := HahnSeries.single 1 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let p : k⸨X⸩[X] := X^13 - C t
  let L := p.SplittingField
  letI := IsSplittingField.finiteDimensional L p
  have hs : p.Separable := separable_X_pow_sub_C t
    ((CharP.cast_eq_zero_iff k⸨X⸩ 3 13).not.mpr (by decide)) ht
  letI : IsGalois k⸨X⸩ L := IsGalois.of_separable_splitting_field hs
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    Odd.of_dvd_nat (show Odd 39 from ⟨19,rfl⟩) (splitting_degree_dvd k), ?_⟩
  have hd : (p.map (algebraMap k⸨X⸩ L)).degree ≠ 0 := by
    rw [degree_map, show p = X^13 - C t from rfl, degree_X_pow_sub_C (by decide)]
    norm_num
  obtain ⟨x, hx⟩ := (IsSplittingField.splits L p).exists_eval_eq_zero hd
  rw [eval_map_algebraMap] at hx
  let T := param k 13
  let hT := positive k 13 (by decide)
  let pb := powerBasis T hT (LaurentEmbedding.Extension.identify T hT) (LaurentEmbedding.Extension.algebraMap_apply T hT)
  have hm : minpoly k⸨X⸩ pb.gen = p := minpoly_uniformizer k 13 (by decide)
  exact ⟨pb.lift x (by rwa [hm])⟩

open ClassicalArtinLocalConstants CubicInductionConstant CubicEmbeddingRepresentation
open CubicNormalOverfield FiniteGaloisRepresentations ArtinTraceCharacter LocalWeil
open scoped Classical CubicNormalOverfield



local notation "T₁₃" => FieldExt k 13 (Nat.succ_pos 12)
local instance : Algebra.IsSeparable k⸨X⸩ T₁₃ := separable k 13 _ (by decide)

theorem odd_closure_thirteen : Odd (Module.finrank k⸨X⸩ (overfield k⸨X⸩ T₁₃)) := by
  obtain ⟨L,_,_,_,_,ho,⟨i⟩⟩ := exists_odd_galois k
  exact odd_finrank k⸨X⸩ T₁₃ L ho i

theorem thirteen_constants (ψ : LocalAddCharData k⸨X⸩) :
    discriminantDet k⸨X⸩ T₁₃ = 1 ∧ langlandsConstant k⸨X⸩ T₁₃ ψ = 1 :=
  odd_closure _ _ (odd_closure_thirteen k) ψ

theorem restriction_thirteen (ψ : LocalAddCharData k⸨X⸩)
    (V : FDRep ℂ (W k⸨X⸩)) (hV : smooth k⸨X⸩ V)
    (hw : irreducibleOnWildInertia k⸨X⸩ V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    epsilon T₁₃ (restrict k⸨X⸩ T₁₃ V) (traceAddCharData k⸨X⸩ T₁₃ ψ) s =
      epsilon k⸨X⸩ V ψ s ^ 13 := by
  have ht : ¬ residueCharacteristic k⸨X⸩ ∣ Module.finrank k⸨X⸩ T₁₃ := by
    rw [degree, show residueCharacteristic k⸨X⸩ = 3 from ringChar.eq _ 3]
    decide
  simpa only [degree] using restriction_odd k⸨X⸩ T₁₃ (odd_closure_thirteen k) ht ψ V hV hw hr s


end GL3LLC.Fourier.TamePower.Manuscript

open scoped GL3LLC.Fourier
namespace GL3LLC.Fourier.ManuscriptDescent


open LaurentEmbedding LaurentEmbedding.Extension WittPolar GodementJacquet
open RankThree CompactInducedLine Section17Supercuspidal Section17ClassicalDepth
open CategoryTheory TamePower

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (B : k⸨X⸩) (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m B ξ I χ)
  (hπ : IsSupercuspidal (rep I χ)) (R : Weil k⸨X⸩)
include hm hp hB ht in
/-- Descent through the degree-four and degree-thirteen power covers.
Both determinant and all twisted local factors descend. -/
theorem tame_descent (hw : LocalWeil.irreducibleOnWildInertia k⸨X⸩ R.rep)
    (h4 : UpperMatch T hT m B ξ R 4 (by decide) (by decide))
    (h13 : UpperMatch T hT m B ξ R 13 (by decide) (by decide)) :
    R.det = scalarLine T hT ξ ∧ Match (laurentPsi k) (model I χ hπ).cls R.cls := by
  have hd : R.det = scalarLine T hT ξ :=
    pull_injective k _ _ (determinant_pull T hT h3 m B ξ R _ _ _ h4)
      (determinant_pull T hT h3 m B ξ R _ _ _ h13)
  refine ⟨hd, ?_, ?_⟩
  · change (model I χ hπ).cls.Scalar R.det
    rw [hd]
    exact model_scalar T hT h3 m B ξ I χ ht hπ
  intro ν s
  rw [← Auto.cls_twist, Auto.eps_cls _ _ (laurentPsi_conductor k)]
  change LocalWeil.epsilon k⸨X⸩ (R.twist ν).rep (laurentPsi k) s =
      epsilon k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k) s
  have hw' : LocalWeil.irreducibleOnWildInertia k⸨X⸩ (R.twist ν).rep :=
    LocalWeil.irreducible_wild_twist _ _ hw _
  have hr : 1 < Module.finrank ℂ (R.twist ν).rep := by rw [(R.twist ν).dim]; decide
  apply local_constant_injective
  · rw [epsilon]
    exact mul_ne_zero (Units.ne_zero _) (EpsilonPower.power_ne_zero _ _ _)
  · exact (TamePower.Manuscript.restriction_thirteen k (laurentPsi k) _ (R.twist ν).sm hw' hr s).symm.trans
      ((upper_epsilon T hT h3 m hm hp B hB ξ I χ ht R _ _ _ h13 ν s).2 (by decide))
  · have h := (upper_epsilon T hT h3 m hm hp B hB ξ I χ ht R _ _ _ h4 ν s).1
    rw [← pow_mul] at h
    exact (restriction_four k _ (R.twist ν).sm hw' hr s).symm.trans h

end
end GL3LLC.Fourier.ManuscriptDescent


namespace GL3LLC.Fourier.ManuscriptDescent

open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension TamePower CategoryTheory

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

variable (hlarge : DeformationComparison k) (hsmall : SmallRestriction k)
  (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include hlarge hsmall ht in
/-- The comparison on every monomial adapted model, including inseparable
cubic embeddings and both signs of the order of the source parameter. -/
theorem comparison_reduction :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls := by
  by_cases hpos : 3 < m
  · exact large_comparison hlarge T hT h3 m hp c β hprod ξ I χ ht hpos
  have hm : m = 1 ∨ m = 2 := by omega
  obtain ⟨w,η,hn,hU,hu,hw,hwt,hr,_,had,hγ,hΓ,hΓ',he⟩ :=
    critical_parameter m hp c T hT h3 β hprod ξ I χ ht
  have hβ := ord_critical w m hw hwt.symm (by omega) hp
  have hs : IsSupercuspidal (rep I χ) :=
    AutomorphicCubic.adapted_supercuspidal k⸨X⸩ (Extension _ hU) (cubic_degree _ hU hu)
      (Extension.residue _ hU) (uniformizer _ hU) (uniformizer_isUniformizer _ hU)
      m (by omega) hp (laurentPsi k) (laurentPsi_conductor k) (ringChar.eq _ 3)
      (identify _ hU (critical w m)) hβ η I χ had _ ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hr' : Represents w (gamma m hp (critical w m) hn η) := by rwa [hγ]
  have upper := upper_of_critical hlarge hsmall m hp c η I χ hm w hw hwt hn hU hu had hr' hΓ'
  have hwild := (basic_properties m hp c _ hΓ').2.2.2.2
  have h := tame_descent _ hU hu m (by omega) hp _ hβ η I χ had hs
    (parameter m hp c _ hΓ') hwild
    (upper 4 (by decide) (by decide) (Or.inl rfl))
    (upper 13 (by decide) (by decide) (Or.inr rfl))
  have hline := AutoClass.scalar_unique
    (model_scalar _ hU hu m _ η I χ had hs) (model_scalar T hT h3 m β ξ I χ ht hs)
  rw [he, hline] at h
  exact ⟨hΓ,hs,h⟩

end
end GL3LLC.Fourier.ManuscriptDescent

namespace GL3LLC.Fourier.ManuscriptDescent
open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

variable (hlarge : DeformationComparison k) (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include hlarge ht

theorem laurent_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls :=
  comparison_reduction hlarge small_restriction T hT h3 m hp c β hprod ξ I χ ht

/-- All character twists and complex arguments, including the
change of additive character and both standard L-factors. -/
theorem equal_characteristic_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      let R := parameter m hp c Γ hΓ
      let a := (model I χ hs).cls
      LocalWeil.Irreducible k⸨X⸩ R.rep ∧ Module.finrank ℂ R.rep = 3 ∧
      R.det = scalarLine T hT ξ ∧ a.Scalar (scalarLine T hT ξ) ∧
      (∀ ψ : LocalAddCharData k⸨X⸩, StandardMatch ψ a R.cls) ∧
      ∀ (ν : ContinuousQuasiChar k⸨X⸩) (Φ : LocalWeil.W k⸨X⸩) (s : ℂ),
        (R.cls.twist ν).standardL Φ s = 1 ∧ (a.twist ν).standardL s = 1 := by
  obtain ⟨hΓ,hs,hd,hm⟩ := laurent_comparison hlarge T hT h3 m hp c β hprod ξ I χ ht
  have h := (standardMatch_iff _ (laurentPsi_conductor k) _ _).mpr hm
  refine ⟨hΓ,hs,(parameter _ _ _ _ hΓ).irr,(parameter _ _ _ _ hΓ).dim,hd,?_,
    fun ψ => h.change ψ,fun ν Φ s => ⟨WeilClass.standardL_twist _ ν Φ s,
      AutoClass.standardL_eq_one _ s⟩⟩
  rw [← hd]
  exact h.1

end
end GL3LLC.Fourier.ManuscriptDescent
