import GL3LLC.BoundaryLinear

/-!
# The boundary stationary sum before cancellation

At the boundary the normalized restriction on the inducing character
still reaches the stationary depth for every twist. The lambda factor
and the determinant correction transport the Gaussian to the base
field. We retain the norm-dual element and its phase for comparison
with the value of the correction on the principal factor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicInductionConstant CubicResidueData CubicDiscriminantCharacter
open CubicStationaryArithmetic ArtinTraceCharacter CubicDeepStationary
open scoped CubicNormalOverfield

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (D : CubicParameter F m)
  [Algebra.IsSeparable F D.E] [IsTopologicalRing F] [IsModuleTopology F D.E]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hdiff : D.HasDifferent h)
  (χ : ContinuousQuasiChar D.E)
  (hχ : ∀ u : D.Eˣ, u ∈ unitFiltration D.E (jmin m h) →
    χ u = ψ.character (Algebra.trace F D.E (D.β * ((u : D.E) - 1 - ((u : D.E) - 1)^2 / 2))))
  (ν : LocalQuasiCharData F)

include hψ hchar hm hp hdiff hχ in
/-- The raw local constant with its quadratic phase, for every admissible denominator. -/
theorem boundary_stationary_sum :
    letI := residueFieldFintype F
    let d := ν.conductor - 1
    let ψD := traceAddCharData F D.E ψ
    ∃ (c : F) (θ : LocalQuasiCharData D.E) (x : D.Eˣ) (a : ringOfIntegers D.E) (q : D.E),
      CubicWeil.Linearizes F ψ ν c ∧
      θ.character = χ * (ν.character * discriminantDet F D.E).compNorm ∧
      θ.conductor = S m d - h + 1 ∧
      (x : D.E) = D.β + algebraMap F D.E c ∧
      (a : D.E) = (x : D.E) * (D.pi : D.E) ^ S m d ∧
      q ∈ lattice D.E (-((h : ℤ) + d)) ∧
      (∀ y : D.E, y ∈ lattice D.E (statDepth m h d : ℤ) →
        ψD.character (q * y) = ψ.character (c * Algebra.norm F y)) ∧
      ∀ Γ : AdmissibleGamma D.E θ ψD,
        (langlandsConstant F D.E ψ : ℂ) * deltaFinite θ ψD Γ =
          (χ x : ℂ)⁻¹ * (ν.character (normUnits F D.E x) : ℂ)⁻¹ *
          (ψ.character (Algebra.trace F D.E D.β + 3 * c) : ℂ) *
          (ψD.character (-(q ^ 2 / (2 * (x : D.E)))) : ℂ) *
          (if Even (S m d) then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F ψ hψ) (D.resEquiv.symm (residueMap D.E a)) else 1) := by
  letI := residueFieldFintype F
  let d := ν.conductor - 1
  let δ := discriminantCharacter F D.E hchar D.res D.pi D.uniformizer
  let ψD := traceAddCharData F D.E ψ
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm, hz])
  have hram := ramification_three F D.E D.degree D.res
  have hcD := CubicTraceImage.traceAddCharData_conductor F D.E D.degree D.res h
    D.pi D.uniformizer hdiff ψ hψ
  obtain ⟨c, hc, hν⟩ := CubicTwistLinearizer.exists_coefficient F hchar ψ hψ ν d rfl
  have hlin : CubicWeil.Linearizes F ψ ν c := by
    refine ⟨hc, hν, ?_⟩
    change ∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
      ν.character u = ψ.character (c * ((u : F) - 1))
    rcases hc with ⟨hd, rfl⟩ | ⟨hd, hord⟩
    · simpa only [hd, Nat.zero_div, zero_mul] using hν
    · have h2 : ord F (2 : F) = 0 :=
        ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
          (by rw [hchar]; norm_num)
      have horder : ord F c = ((-((ν.conductor : ℤ) + ψ.conductor)) : WithTop ℤ) := by
        rw [hord, hψ]
        norm_cast
        omega
      exact StationaryQuadraticConductor.quadratic_linearization_restrict
        F ν.character ψ.character ψ.conductor ψ.isConductor ν.conductor
        (d / 3 + 1) (d / 2 + 1) (by omega) (by omega) (by omega) c horder h2 hν
  have ht := discriminant_trivial_on_principal F D.E D.degree D.res hchar h
    D.pi D.uniformizer hdiff ψ hψ
  have htwist (u : Fˣ) (hu : u ∈ unitFiltration F (d / 3 + 1)) :
      (ν.character * δ) u = ψ.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
    have hd : δ u = 1 := ht u (unitFiltration_antitone F (by omega) hu)
    rw [ContinuousQuasiChar.mul_apply, hd, mul_one, hν u hu]
  have hj := (normalized_depth (d := d) hh hm.ge (by omega) hp).1
  obtain ⟨q, θ, x, a, hq, hdual, _, hθ, hcond, hx, ha, _, _, _, hvalue⟩ :=
    StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript F D.E
      D.degree hram D.res hchar m h d (by omega) hh hm.ge hp D.pi D.uniformizer hdiff
      ψ hψ ψD hcD rfl (basePsi F ψ hψ) (extensionPsi F D.E D.degree D.res ψ hψ)
      D.resEquiv (commonResidue_apply F D.E D.degree D.res)
      (basePsi_normalization F ψ hψ) (extensionPsi_compat F D.E D.degree D.res ψ hψ)
      χ (ν.character * δ) D.β c D.order hc
      (fun u hu => hχ u (unitFiltration_antitone D.E hj hu)) htwist
  have hdet : discriminantDet F D.E = δ :=
    discriminantDet_eq_discriminantCharacter F D.E hchar D.res D.pi D.uniformizer
  refine ⟨c, θ, x, a, q, hlin, ?_, hcond, hx, ha, hq, hdual, ?_⟩
  · rw [hdet]
    exact hθ
  intro Γ
  have hxord : ord D.E (x : D.E) = ((-(S m d : ℤ)) : WithTop ℤ) := by
    rw [hx]
    exact AutomorphicCubic.shift_order F D.E D.degree D.res m hp D.β D.order ψ ν c
      (IwahoriDeterminantPhase.of_linearizes F ψ ν c hlin)
  have hg := CubicLambdaGaussian.lambdaOver_gaussian F D.E (CubicNormalOverfield.overfield F D.E)
    D.degree D.res hchar h D.pi D.uniformizer hdiff D.resEquiv
    (commonResidue_apply F D.E D.degree D.res) ψ hψ (basePsi F ψ hψ)
    (basePsi_ne_one F ψ hψ) (basePsi_normalization F ψ hψ)
    (extensionPsi F D.E D.degree D.res ψ hψ) (extensionPsi_compat F D.E D.degree D.res ψ hψ)
    (S m d) (by unfold S; omega) x hxord a ha
  have htX : ψD.character (x : D.E) = ψ.character (Algebra.trace F D.E D.β + 3 * c) := by
    rw [hx, traceAddCharData_apply, map_add, Algebra.trace_algebraMap, D.degree, nsmul_eq_mul]
    norm_num
  rw [hvalue Γ, htX, ← hg]
  simp only [ContinuousQuasiChar.mul_apply, Units.val_mul, mul_inv, langlandsConstant,
    nstar, δ, ψD]
  ring

end GL3LLC.CubicParameter
