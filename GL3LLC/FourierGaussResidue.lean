import GL3LLC.LaurentCubicBasis
import GL3LLC.CubicGaussianTransport
import GL3LLC.CubicScalarTwist

/-!
# Residual Gaussians in Laurent coordinates

The base uniformizer and the cubic source uniformizer both select a
single Laurent coefficient. The common residue isomorphism preserves
constants, so the normalized sums can be evaluated in the coefficient
field, even for an inseparable cubic parameter.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open CloseFields LaurentEmbedding LaurentEmbedding.Extension HahnSeries
open CubicResidueData CubicTwistResidue ResidualCharThree StationaryGaussianFactor

noncomputable section

variable (K : Type) [Field K] [Finite K]

theorem laurentUniformizer_isUniformizer :
    (ValuativeRel.valuation K⸨X⸩).IsUniformizer (laurentUniformizer K : K⸨X⸩) :=
  (ord_eq_one_iff_isUniformizer _ _).mp (laurentUniformizer_ord K)

/-- The leading digit on the base side uses z as the uniformizer. -/
theorem high_leading_residue (d : ℕ) (c : K⸨X⸩) (hc : ord K⸨X⸩ c = ↑(-(d : ℤ))) :
    residueMap K⸨X⸩ (leadingUnit K⸨X⸩ (laurentUniformizer K)
      (laurentUniformizer_isUniformizer K) d c hc) = laurentResidue K (c.coeff (-(d : ℤ))) := by
  rw [← laurent_residue_coeff]
  change laurentResidue K ((c * (laurentUniformizer K : K⸨X⸩)^d).coeff 0) = _
  rw [laurentUniformizer, laurentIntegers_coe, ofPowerSeries_X,
    single_pow, nsmul_eq_mul, mul_one, one_pow, coeff_mul_single, zero_sub, mul_one]

variable {K} (T : K⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)

/-- The residue map of the substitution fixes the constants. -/
theorem extension_residue_constant (b : K) :
    extensionResidueMap K⸨X⸩ (Extension T hT) (laurentResidue K b) = laurentResidue K b := by
  let a := laurentIntegers K (PowerSeries.C b)
  have he : extensionResidueMap K⸨X⸩ (Extension T hT) (residueMap K⸨X⸩ a) =
      residueMap (Extension T hT)
        (algebraMap (ringOfIntegers K⸨X⸩) (ringOfIntegers (Extension T hT)) a) :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation K⸨X⸩) (ValuativeRel.valuation (Extension T hT)) a
  refine he.trans (congrArg (residueMap (Extension T hT)) ?_)
  apply Subtype.ext
  change algebraMap K⸨X⸩ (Extension T hT) (a : K⸨X⸩) = identify T hT (a : K⸨X⸩)
  unfold a
  rw [Extension.algebraMap_apply, laurentIntegers_coe, ofPowerSeries_C]
  exact congrArg (identify T hT) (embed_C T hT b)

/-- The leading digit on the cubic source side uses the source variable u. -/
theorem low_leading_residue (m : ℕ) (B : K⸨X⸩) (hB : ord K⸨X⸩ B = ↑(-(m : ℤ))) :
    (commonResidue K⸨X⸩ (Extension T hT) (cubic_degree T hT h3) (residue T hT)).symm
      (residueMap (Extension T hT) (leadingUnit (Extension T hT) (uniformizer T hT)
        (uniformizer_isUniformizer T hT) m (identify T hT B) hB)) =
      laurentResidue K (B.coeff (-(m : ℤ))) := by
  rw [RingEquiv.symm_apply_eq, commonResidue_apply, extension_residue_constant,
    ← high_leading_residue K m B hB]
  apply congrArg (residueMap (Extension T hT))
  apply Subtype.ext
  change B * (single 1 1 : K⸨X⸩) ^ m = B * (laurentUniformizer K : K⸨X⸩) ^ m
  rw [laurentUniformizer, laurentIntegers_coe, ofPowerSeries_X]

variable [CharP K 3]

/-- Compatibility of the residue character with the absolute trace
character of the coefficient field. -/
theorem laurent_basePsi (K : Type) [Field K] [Finite K] [CharP K 3] (b : K) :
    basePsi K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K) (laurentResidue K b) =
      absoluteTraceAddCharThree K standardPsi0 b := by
  rw [← basePsi_normalization, laurentPsi_teichmuller]

/-- Transport the normalized quadratic sum without changing its sign. -/
theorem laurent_G (K : Type) [Field K] [Finite K] [CharP K 3] (b : K) :
    letI := residueFieldFintype K⸨X⸩
    letI := Fintype.ofFinite K
    CubicQuadraticGauss.G (ResidueField K⸨X⸩)
      (basePsi K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K)) (laurentResidue K b) =
      CubicQuadraticGauss.G K (absoluteTraceAddCharThree K standardPsi0) b := by
  letI := residueFieldFintype K⸨X⸩
  letI := Fintype.ofFinite K
  exact CubicGaussianTransport.G_ringEquiv _ _ (laurentResidue K) _ _ (laurent_basePsi K) b

theorem low_G (m : ℕ) (B : K⸨X⸩) (hB : ord K⸨X⸩ B = ↑(-(m : ℤ))) :
    letI := residueFieldFintype K⸨X⸩
    letI := Fintype.ofFinite K
    CubicQuadraticGauss.G (ResidueField K⸨X⸩)
      (basePsi K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K))
      ((commonResidue K⸨X⸩ (Extension T hT) (cubic_degree T hT h3) (residue T hT)).symm
        (residueMap (Extension T hT) (leadingUnit (Extension T hT) (uniformizer T hT)
          (uniformizer_isUniformizer T hT) m (identify T hT B) hB))) =
      CubicQuadraticGauss.G K (absoluteTraceAddCharThree K standardPsi0) (B.coeff (-(m : ℤ))) := by
  rw [low_leading_residue T hT h3, laurent_G]

variable (K)

theorem high_G (d : ℕ) (c : K⸨X⸩) (hc : ord K⸨X⸩ c = ↑(-(d : ℤ))) :
    letI := residueFieldFintype K⸨X⸩
    letI := Fintype.ofFinite K
    CubicQuadraticGauss.G (ResidueField K⸨X⸩)
      (basePsi K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K))
      (residueMap K⸨X⸩ (leadingUnit K⸨X⸩ (laurentUniformizer K)
        (laurentUniformizer_isUniformizer K) d c hc)) =
      CubicQuadraticGauss.G K (absoluteTraceAddCharThree K standardPsi0) (c.coeff (-(d : ℤ))) := by
  rw [high_leading_residue, laurent_G]

/-- Before taking the third power, the scalar branch uses the
quadratic coefficient divided by two. -/
theorem high_stationary (d : ℕ) (c : K⸨X⸩) (hc : ord K⸨X⸩ c = ↑(-(d : ℤ))) :
    letI := Fintype.ofFinite K
    stationaryGaussian K⸨X⸩ (laurentPsi K) (laurentUniformizer K) d c =
      if Even d then CubicQuadraticGauss.G K
        (absoluteTraceAddCharThree K standardPsi0) (c.coeff (-(d : ℤ)) / 2) else 1 := by
  letI := Fintype.ofFinite K
  letI := residueFieldFintype K⸨X⸩
  let Ψ := basePsi K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K)
  let π := laurentUniformizer K
  have hπ := laurentUniformizer_isUniformizer K
  rcases Nat.even_or_odd d with he | ho
  · rw [if_pos he]
    have hchar : residueCharacteristic K⸨X⸩ = 3 := ringChar.eq _ 3
    have h2 : ord K⸨X⸩ (2 : K⸨X⸩) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic K⸨X⸩ (by norm_num)
        (by rw [hchar]; norm_num)
    have hl (z : ResidueField K⸨X⸩) :
        ((laurentPsi K).character ((teichmuller K⸨X⸩ z : K⸨X⸩) * (π : K⸨X⸩) ^ (-(0 : ℤ))) : ℂ) =
          Ψ (1 * z) := by
      simpa using basePsi_normalization K⸨X⸩ (laurentPsi K) (laurentPsi_conductor K) z
    obtain ⟨a, ha, _, _, _, hg⟩ :=
      StationaryGaussianResidue.exists_stationaryGaussian_residue K⸨X⸩ (laurentPsi K)
        0 d (Nat.zero_le _) (by simpa using he) (by simp)
        π hπ h2 (CubicDiscriminantCharacter.residue_char_ne_two K⸨X⸩ hchar) Ψ 1 hl c hc
    have ha' : a = leadingUnit K⸨X⸩ π hπ d c hc := Subtype.ext ha
    have hG : stationaryGaussian K⸨X⸩ (laurentPsi K) π d c =
        CubicQuadraticGauss.G (ResidueField K⸨X⸩) Ψ (residueMap K⸨X⸩ a / 2) := by
      simpa only [Nat.sub_zero, one_mul, CubicQuadraticGauss.G, residueCard] using hg
    rw [hG, ha', high_leading_residue K d c hc, ← laurent_G K]
    simp only [map_div₀, map_ofNat]
    rfl
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), stationaryGaussian_of_odd _ _ _ ho]

theorem high_stationary_cube (d : ℕ) (c : K⸨X⸩) (hc : ord K⸨X⸩ c = ↑(-(d : ℤ))) :
    letI := Fintype.ofFinite K
    stationaryGaussian K⸨X⸩ (laurentPsi K) (laurentUniformizer K) d c ^ 3 =
      if Even (3 * d) then CubicQuadraticGauss.G K
        (absoluteTraceAddCharThree K standardPsi0) (c.coeff (-(d : ℤ))) else 1 := by
  rw [CubicScalarTwist.stationaryGaussian_cube _ (ringChar.eq _ 3) _ (laurentPsi_conductor K)
    d c hc _ (laurentUniformizer_isUniformizer K), high_G]

end

end GL3LLC.Fourier
