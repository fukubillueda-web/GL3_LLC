import GL3LLC.LaurentConstants
import GL3LLC.FourierJetTrace
import GL3LLC.FourierTwist
import GL3LLC.DeformationCharacters

/-!
# Fourier parameters over constant-field extensions

The complementary tame factor and every twisting character are pulled
back by the norm of the unramified Laurent extension. The first
parameter has rank three on every fiber, and the rank of the second
transform depends only on the two initial Swan conductors.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction WittPolar LaurentConstants CubicResidueData

noncomputable section

variable {k K : Type} [Field k] [Finite k] [Field K] [Finite K] (f : k →+* K)

section Constants

variable (χ : ContinuousQuasiChar k⸨X⸩)

/-- Base change by the norm for the coefficient embedding f. -/
def baseChange : ContinuousQuasiChar K⸨X⸩ :=
  ContinuousQuasiChar.compNorm (S := Extension f) χ

theorem baseChange_apply (u : K⸨X⸩ˣ) :
    baseChange f χ u = χ (normUnits k⸨X⸩ (Extension f) u) := rfl

theorem baseChange_isConductor (m : ℕ) :
    IsMultiplicativeConductor K⸨X⸩ (baseChange f χ) m ↔
      IsMultiplicativeConductor k⸨X⸩ χ m :=
  unramified_multiplicativeConductor_compNorm k⸨X⸩ (Extension f)
    (Extension.ramification f) χ m

@[simp] theorem baseChange_conductor :
    (canonicalLocalQuasiCharData K⸨X⸩ (baseChange f χ)).conductor =
      (canonicalLocalQuasiCharData k⸨X⸩ χ).conductor :=
  (canonicalLocalQuasiCharData _ _).isConductor.unique
    ((baseChange_isConductor f χ _).mpr (canonicalLocalQuasiCharData _ χ).isConductor)

@[simp] theorem baseChange_sw : sw (baseChange f χ) = sw χ := by
  rw [sw, sw, baseChange_conductor]

theorem baseChange_trivial_iff (r : ℕ) :
    QuasiCharTrivialOnUnitFiltration K⸨X⸩ (baseChange f χ) r ↔
      QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ r := by
  have h := (canonicalLocalQuasiCharData _ (baseChange f χ)).trivialOnUnitFiltration_iff r
  rw [baseChange_conductor] at h
  exact h.trans ((canonicalLocalQuasiCharData _ χ).trivialOnUnitFiltration_iff r).symm

theorem baseChange_tame (hχ : QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ 1) :
    QuasiCharTrivialOnUnitFiltration K⸨X⸩ (baseChange f χ) 1 :=
  (baseChange_trivial_iff f χ 1).mpr hχ

theorem baseChange_parameter :
    baseChange f χ (parameterUnit K) = χ (parameterUnit k) ^ constDegree f := by
  rw [baseChange_apply, ← map_pow]
  apply congrArg χ
  apply Units.ext
  rw [coe_normUnits, norm_apply, Units.val_pow_eq_pow_val, parameterUnit_val]
  exact Extension.norm_parameter f

theorem baseChange_constant (a : Kˣ) :
    baseChange f χ (constantUnit K a) =
      χ (constantUnit k (letI := f.toAlgebra; normUnits k K a)) := by
  rw [baseChange_apply]
  apply congrArg χ
  apply Units.ext
  rw [coe_normUnits, norm_apply, constantUnit_coe]
  letI := f.toAlgebra
  exact Extension.norm_constant f (a : K)

/-- At the identity embedding, even the unramified part is unchanged. -/
@[simp] theorem baseChange_id : baseChange (RingHom.id k) χ = χ := by
  apply ContinuousMonoidHom.ext
  intro u
  rw [baseChange_apply]
  apply congrArg χ
  apply Units.ext
  rw [coe_normUnits, norm_apply]
  have hx : WittLift.map (RingHom.id k) (u : k⸨X⸩) = u := by
    ext j
    rw [WittLift.map_coeff, RingHom.id_apply]
  have hd : constDegree (RingHom.id k) = 1 := by
    rw [show RingHom.id k = algebraMap k k from rfl, constDegree_algebraMap,
      Module.finrank_self]
  have he : algebraMap k⸨X⸩ (Extension (RingHom.id k)) (u : k⸨X⸩) =
      Extension.identify (RingHom.id k) (u : k⸨X⸩) := by
    rw [Extension.algebraMap_apply, hx]
  change Algebra.norm k⸨X⸩ (Extension.identify (RingHom.id k) (u : k⸨X⸩)) = (u : k⸨X⸩)
  rw [← he, Algebra.norm_algebraMap, Extension.degree, hd, pow_one]

end Constants

section Family

variable [CharP k 3] {n : ℕ}

/-- Specialization of the fixed tame factor, including its value on
the Laurent parameter. -/
def familyTame (a : WittPolar.Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩)
    (y : k[X] →+* K) : ContinuousQuasiChar K⸨X⸩ :=
  baseChange (y.comp Polynomial.C) (Γ / character a)

theorem familyTame_trivial (a : WittPolar.Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩)
    (hr : Represents a Γ) (y : k[X] →+* K) :
    QuasiCharTrivialOnUnitFiltration K⸨X⸩ (familyTame a Γ y) 1 :=
  baseChange_tame _ _ hr.tame_quotient

omit [Finite k] [CharP k 3] in
@[simp] theorem eval_zero_constants :
    (Polynomial.evalRingHom (0 : k)).comp Polynomial.C = RingHom.id k := by
  ext x
  exact Polynomial.eval_C

@[simp] theorem familyTame_zero (a : WittPolar.Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩) :
    familyTame a Γ (Polynomial.evalRingHom (0 : k)) = Γ / character a := by
  rw [familyTame, eval_zero_constants, baseChange_id]

/-- The source character in the fiber with residue field K. -/
def familyGamma [CharP K 3] (a : WittPolar.Vector k n) (e l : ℕ)
    (Γ : ContinuousQuasiChar k⸨X⸩) (y : k[X] →+* K) : ContinuousQuasiChar K⸨X⸩ :=
  deformedGamma a e l y (familyTame a Γ y)

@[simp] theorem familyGamma_zero (a : WittPolar.Vector k n) (e l : ℕ)
    (Γ : ContinuousQuasiChar k⸨X⸩) :
    familyGamma a e l Γ (Polynomial.evalRingHom (0 : k)) = Γ := by
  rw [familyGamma, familyTame_zero, deformedGamma_zero]

/-- The entire rank-three parameter specializes to the initial one. -/
theorem family_parameter_zero (a : WittPolar.Vector k n) (m e l : ℕ) (hp : ¬ 3 ∣ m)
    (c : kˣ) (Γ : ContinuousQuasiChar k⸨X⸩) (hΓ : sw Γ = m) :
    let y := Polynomial.evalRingHom (0 : k)
    let c' := Units.map (y.comp Polynomial.C).toMonoidHom c
    let Γ' := familyGamma a e l Γ y
    ∃ hΓ' : sw Γ' = m, parameter m hp c' Γ' hΓ' = parameter m hp c Γ hΓ := by
  intro y c' Γ'
  have he : c' = c := by
    apply Units.ext
    exact Polynomial.eval_C
  have h : Γ' = Γ := familyGamma_zero a e l Γ
  have hΓ' : sw Γ' = m := by rw [h, hΓ]
  refine ⟨hΓ', ?_⟩
  rw [he]
  exact parameter_congr m hp c Γ hΓ Γ' hΓ' h

variable [CharP K 3]

theorem familyGamma_sw (a : WittPolar.Vector k n) (m e l : ℕ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (Γ : ContinuousQuasiChar k⸨X⸩) (hr : Represents a Γ) (y : k[X] →+* K) :
    sw (familyGamma a e l Γ y) = m :=
  (deformed_characters a m e l 1 ha hm hpos hp he hml hl y
    (familyTame a Γ y) (familyTame_trivial a Γ hr y)).2.2.2.1

/-- The first Fourier parameter and its twist are simple on every
fiber. The resulting Swan conductor is independent of the point, hence
so is the rank of the second transform from zero. -/
theorem constant_family (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (Γ : ContinuousQuasiChar k⸨X⸩) (hr : Represents a Γ) (y : k[X] →+* K)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    let g := y.comp Polynomial.C
    let c' := Units.map g.toMonoidHom c
    let Γ' := familyGamma a e l Γ y
    let ν' := baseChange g ν
    let S := max m (3 * sw ν)
    ∃ hΓ : sw Γ' = m,
      let V := sigma m hp c' Γ' hΓ
      let U := twist V (lift K⸨X⸩ ν')
      smooth K⸨X⸩ V ∧ Irreducible K⸨X⸩ V ∧ Module.finrank ℂ V = 3 ∧
      swan K⸨X⸩ V = m ∧ irreducibleOnWildInertia K⸨X⸩ V ∧
      ∃ (hs : smooth K⸨X⸩ U) (hi : Irreducible K⸨X⸩ U),
        let R := transform K standardPsi0 .zero U hs hi
        Module.finrank ℂ U = 3 ∧ swan K⸨X⸩ U = S ∧
        smooth K⸨X⸩ R ∧ Irreducible K⸨X⸩ R ∧
        Module.finrank ℂ R = 3 + S ∧ swan K⸨X⸩ R = S := by
  intro g c' Γ' ν' S
  have hΓ : sw Γ' = m :=
    familyGamma_sw a m e l ha hm hpos hp he hml hl Γ hr y
  let V := sigma m hp c' Γ' hΓ
  let U := twist V (lift K⸨X⸩ ν')
  obtain ⟨hs, hi, hd, hw, hir⟩ := basic_properties m hp c' Γ' hΓ
  have hs' : smooth K⸨X⸩ U := smooth_twist K⸨X⸩ V ν' hs
  have hi' : Irreducible K⸨X⸩ U := CubicWeil.irreducible_twist _ V _ hi
  have hd' : Module.finrank ℂ U = 3 := (finrank_twist _ _).trans hd
  have hw' : swan K⸨X⸩ U = S := by
    apply (sigma_twist_swan m hp c' Γ' hΓ ν').trans
    rw [show sw ν' = sw ν from baseChange_sw g ν]
  obtain ⟨hsR, hiR, hdR, hwR⟩ := transform_simple K standardPsi0 standard_ne_one .zero U hs' hi'
    (by simp [Source.allowed])
  exact ⟨hΓ, hs, hi, hd, hw, hir, hs', hi', hd', hw', hsR, hiR,
    hdR.trans (by rw [Source.rank, hd', hw']), hwR.trans hw'⟩

end Family

end
end GL3LLC.Fourier
