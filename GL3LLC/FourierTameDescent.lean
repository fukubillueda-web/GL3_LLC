import GL3LLC.FourierMatrixTransfer
import GL3LLC.OddClosureConstant
import GL3LLC.FourierDeformation

/-!
# Descent along the covers of degrees four and thirteen

Matching on both covers determines the determinant by norm pullback.
The two comparison identities give the thirteenth and sixteenth powers
of every twisted local factor, which determine the underlying scalar.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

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


/-- An adapted model matching the actual restriction on the a-fold
power cover, with the square of the four field maps specified. -/
def UpperMatch (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3]) : Prop :=
  letI := separable_of_modEq k a ha hmod
  ∃ (U V : k⸨X⸩) (hU : 0 < U.order) (hV : 0 < V.order),
    U.order = (a : ℤ) ∧ ∃ hv : V.order = 3,
    (∀ x, embed U hU (embed T hT x) = embed V hV (embed (param k a) (positive k a ha) x)) ∧
    ∃ (J : Subgroup (Group3 k⸨X⸩)) (η : J →* ℂˣ) (hs : IsSupercuspidal (rep J η))
      (R' : Weil k⸨X⸩),
      CubicAdapted V hV hv (a*m) (embed U hU B) (normLine U hU ξ) J η ∧
      Nonempty (LocalWeil.restrict k⸨X⸩ (FieldExt k a ha) R.rep ≅ R'.rep) ∧
      Match (laurentPsi k) (model J η hs).cls R'.cls

namespace TamePower

variable (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])

omit [CharP k 3] in
include h3 hmod in
/-- Restriction of the source character to scalars commutes with norm
pullback, including for inseparable cubic substitutions. -/
theorem scalar_pull (U V : k⸨X⸩) (hU : 0 < U.order) (hV : 0 < V.order)
    (hu : U.order = (a : ℤ))
    (hsq : ∀ x, embed U hU (embed T hT x) = embed V hV (embed (param k a) (positive k a ha) x)) :
    scalarLine V hV (normLine U hU ξ) = pull k a ha (scalarLine T hT ξ) := by
  let E := Extension T hT
  let L := FieldExt k a ha
  let M := Extension U hU
  letI : Algebra E M := Extension.algebra U hU
  letI : Algebra L M := Extension.algebra V hV
  letI : Module.Finite E M := Extension.finite U hU
  letI : Algebra k⸨X⸩ M := ((algebraMap E M).comp (algebraMap k⸨X⸩ E)).toAlgebra
  letI : IsScalarTower k⸨X⸩ E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k⸨X⸩ L M := IsScalarTower.of_algebraMap_eq hsq
  have hcop : (Module.finrank k⸨X⸩ E).Coprime (Module.finrank k⸨X⸩ L) := by
    rw [cubic_degree T hT h3, TamePower.degree k a ha]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold Nat.ModEq at hmod; omega)
  have hd : Module.finrank E M = Module.finrank k⸨X⸩ L := by
    have h := Extension.degree U hU
    rw [hu,Int.toNat_natCast] at h
    exact h.trans (TamePower.degree k a ha).symm
  apply ContinuousMonoidHom.ext
  intro u
  have h := BoundaryCompositum.norm_baseChange k⸨X⸩ E L M hcop hd (u : k⸨X⸩)
  apply congrArg ξ
  apply Units.ext
  exact h

include h3 in
theorem determinant_pull (h : UpperMatch T hT m B ξ R a ha hmod) :
    pull k a ha R.det = pull k a ha (scalarLine T hT ξ) := by
  letI := separable_of_modEq k a ha hmod
  obtain ⟨U,V,hU,hV,hu,hv,hsq,J,η,hs,R',had,⟨i⟩,hmatch⟩ := h
  have hdet : R'.det = scalarLine V hV (normLine U hU ξ) :=
    AutoClass.scalar_unique hmatch.1 (model_scalar V hV hv _ _ _ J η had hs)
  rw [← scalar_pull T hT h3 ξ a ha hmod U V hU hV hu hsq, ← hdet]
  let S : Weil (FieldExt k a ha) := R'
  have hd := LocalWeil.determinant_restrict_norm k⸨X⸩ (FieldExt k a ha) R.rep S.rep i
      R.det S.det R.det_spec S.det_spec
  exact ContinuousMonoidHom.ext fun u => (hd u).symm

include hm hp hB ht in
private theorem model_swan (ν : ContinuousQuasiChar k⸨X⸩) :
    swanConductor k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) = max m (3 * sw ν) := by
  obtain ⟨w,⟨hw,_,hr⟩,_⟩ := standard_representative ν
  have hc := linearizes_of_standard ν w hw hr
  obtain ⟨X,hX,_⟩ := shifted_unit T hT h3 m hp B hB ν _ hc
  exact (automorphic_value T hT h3 m hm hp B hB ξ I χ ht ν _ hc X hX).1

omit [CharP k 3] in
private theorem power_mul (d : ℕ) (s : ℂ) :
    EpsilonPower.power k⸨X⸩ (↑(a*d : ℕ)) s =
      EpsilonPower.power k⸨X⸩ (↑d) s ^ a := by
  unfold EpsilonPower.power
  push_cast
  rw [mul_assoc, Complex.cpow_nat_mul]

include hm hp hB ht in
/-- Comparison on the cover, with the full complex parameter retained. -/
theorem upper_epsilon (h : UpperMatch T hT m B ξ R a ha hmod)
    (ν : ContinuousQuasiChar k⸨X⸩) (s : ℂ) :
    letI := separable_of_modEq k a ha hmod
    let E := FieldExt k a ha
    let Z := LocalWeil.epsilon E (LocalWeil.restrict k⸨X⸩ E (R.twist ν).rep)
      (ArtinTraceCharacter.traceAddCharData k⸨X⸩ E (laurentPsi k)) s
    let Y := epsilon k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k) s
    Z ^ 4 = (Y ^ a) ^ 4 ∧ (a ≡ 1 [MOD 4] → Z = Y ^ a) := by
  letI := separable_of_modEq k a ha hmod
  obtain ⟨U,V,hU,hV,hu,hv,hsq,J,η,hs,R',had,⟨i⟩,hmatch⟩ := h
  let E := FieldExt k a ha
  let S : Weil E := R'
  obtain ⟨j⟩ := LocalWeil.restrict_twist_iso k⸨X⸩ E R.rep S.rep i ν
  have hwe := LocalWeil.epsilon_iso E _ _ (LocalWeil.smooth_restrict k⸨X⸩ E _ (R.twist ν).sm)
    (S.twist ν.compNorm).sm j (ArtinTraceCharacter.traceAddCharData k⸨X⸩ E (laurentPsi k)) s
  have he := hmatch.2 (pull k a ha ν) s
  rw [← Auto.cls_twist, Auto.eps_cls _ _ (laurentPsi_conductor k)] at he
  have hwe' : LocalWeil.epsilon E (LocalWeil.restrict k⸨X⸩ E (R.twist ν).rep)
      (ArtinTraceCharacter.traceAddCharData k⸨X⸩ E (laurentPsi k)) s =
      epsilon k⸨X⸩ (twist k⸨X⸩ (rep J η) (pull k a ha ν)) (laurentPsi k) s := by
    refine hwe.trans ?_
    rw [trace_psi k a ha hmod]
    exact he
  have ha' : ¬ 3 ∣ a := by unfold Nat.ModEq at hmod; omega
  have hp' : ¬ 3 ∣ a*m := Nat.prime_three.not_dvd_mul ha' hp
  have hB' := MatrixTransfer.ord_embed a U hU hu m B hB
  have hd := model_swan T hT h3 m hm hp B hB ξ I χ ht ν
  have hd' := model_swan V hV hv (a*m) (Nat.mul_pos ha hm) hp' _ hB' _ J η had (pull k a ha ν)
  rw [sw_pull k a ha ha', mul_left_comm 3 a, Nat.mul_max_mul_left] at hd'
  have hm' := matrix_transfer T hT h3 a ha hmod U hU hu V hV hv hsq m hm hp B hB ξ I χ ht J η had ν
  dsimp only at hm' ⊢
  rw [hwe',epsilon,epsilon,hd',hd,power_mul, mul_pow _ _ a]
  constructor
  · have hc := hm'.1
    rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _))),one_mul] at hc
    rw [mul_pow, hc]
    exact (mul_pow _ _ 4).symm
  intro ha4
  rw [hm'.2 ha4]

end TamePower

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
  · exact (restriction_thirteen k (laurentPsi k) _ (R.twist ν).sm hw' hr s).symm.trans
      ((upper_epsilon T hT h3 m hm hp B hB ξ I χ ht R _ _ _ h13 ν s).2 (by decide))
  · have h := (upper_epsilon T hT h3 m hm hp B hB ξ I χ ht R _ _ _ h4 ν s).1
    rw [← pow_mul] at h
    exact (restriction_four k _ (R.twist ν).sm hw' hr s).symm.trans h

end
end GL3LLC.Fourier
