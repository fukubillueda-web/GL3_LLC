import GL3LLC.HighTwistRestriction
import GL3LLC.TameQuadraticPullback
import GL3LLC.CubicScalarTwist
import GL3LLC.Section17LoweringUnitLayer

/-!
# Fourth powers in tame restriction

Use a wild character of Swan one in the squared restriction formula for
lines. Pullback preserves the quadratic linearizer, and each stationary
Gaussian has fourth power one. The remaining character evaluations agree
after raising to the extension degree. This determines the fourth power
of the induction constant.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CubicInductionConstant CubicResidueData LocalWeil ArtinTraceCharacter
open StationaryGaussianFactor IwahoriDeterminantPhase

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]


/-- The normalized stationary Gaussian is a fourth root of unity. -/
theorem CubicScalarTwist.stationaryGaussian_fourth (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (d : ℕ) (c : F) (hc : ord F c = ((-(d:ℤ)):WithTop ℤ))
    (ρ : ringOfIntegers F) (hρ : (ValuativeRel.valuation F).IsUniformizer (ρ:F)) :
    stationaryGaussian F ψ ρ d c ^ 4 = 1 := by
  letI := residueFieldFintype F
  rcases Nat.even_or_odd d with hd | hd
  · have h2 : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have hc2 := CubicDiscriminantCharacter.residue_char_ne_two F hchar
    have hlead (z : ResidueField F) :
        (ψ.character ((teichmuller F z : F) * (ρ : F) ^ (-(0 : ℤ))) : ℂ) =
          basePsi F ψ hψ (1 * z) := by
      simpa using basePsi_normalization F ψ hψ z
    obtain ⟨a, _, _, hne, _, hg⟩ :=
      StationaryGaussianResidue.exists_stationaryGaussian_residue F ψ 0 d (Nat.zero_le _)
        (by simpa using hd) (by simpa using hψ) ρ hρ h2 hc2 (basePsi F ψ hψ) 1 hlead c hc
    have hgauss : stationaryGaussian F ψ ρ d c =
        CubicQuadraticGauss.G (ResidueField F) (basePsi F ψ hψ) (residueMap F a / 2) := by
      simpa only [Nat.sub_zero, one_mul, CubicQuadraticGauss.G, residueCard] using hg
    rw [hgauss, show (4:ℕ) = 2*2 by rfl, pow_mul, CubicQuadraticGauss.G_sq _ hc2 _
      (basePsi_ne_one F ψ hψ) _ (div_ne_zero hne (Ring.two_ne_zero hc2)),
      finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero)]
  · rw [stationaryGaussian_of_odd F ψ ρ hd, one_pow]

/-- At the central point only the character evaluations remain in the fourth power. -/
theorem LocalWeil.lineEpsilon_fourth (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ν : LocalQuasiCharData F) (c : Fˣ) (hc : CubicWeil.Linearizes F ψ ν (c:F))
    (Γ : AdmissibleGamma F ν ψ) :
    lineEpsilon F ν ψ Γ (1/2)^4 =
       ((ν.character c : ℂ)⁻¹ * (ψ.character (c:F):ℂ))^4 := by
  have hpos := hc.1.resolve_left (fun h => c.ne_zero h.2)
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let ρ : ringOfIntegers F := ⟨x,(mem_lattice_zero_iff F).mp (by rw [mem_lattice,hx]; simp)⟩
  have hρ : (ValuativeRel.valuation F).IsUniformizer (ρ:F) :=
    (ord_eq_one_iff_isUniformizer F x).mp hx
  have hd := hpos.1
  rw [lineEpsilon_half, CubicScalarTwist.deltaFinite_wild F hchar ψ hψ ν
       (ν.conductor-1) hd (by omega) c hpos.2 hc.2.1 ρ hρ Γ, mul_pow,
       CubicScalarTwist.stationaryGaussian_fourth F hchar ψ hψ _ _ hpos.2 ρ hρ, mul_one]

/-- Choose a character of conductor two so the tame line restriction identity applies. -/
private theorem exists_probe (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (ν : LocalQuasiCharData F) (c : Fˣ),
      ν.conductor = 1+1 ∧ CubicWeil.Linearizes F ψ ν (c:F) := by
  obtain ⟨b, hb⟩ := exists_ord_eq F (-1)
  obtain ⟨χ, hχ, _⟩ := Section17LoweringUnitLayer.exists_lowering_character
    1 (by decide) ψ.character (hψ ▸ ψ.isConductor) b (by simpa using hb)
  let ν : LocalQuasiCharData F := ⟨χ,1+1,hχ⟩
  let d := ν.conductor-1
  have hd : d = 1 := rfl
  obtain ⟨c,hc,hquad⟩ :=
    CubicTwistLinearizer.exists_wild_coefficient F hchar ψ hψ ν d (by omega) rfl
  have hc0 : c ≠ 0 := (ord_ne_top_iff F).mp (by rw [hc]; simp)
  have h2 : ord F (2:F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  refine ⟨ν, Units.mk0 c hc0, rfl, Or.inr ⟨by change 0 < d; omega, hc⟩, hquad, ?_⟩
  have hco : ord F c = ((-((ν.conductor:ℤ) + ψ.conductor)) : WithTop ℤ) := by
    rw [hc, hψ]
    norm_cast
  exact StationaryQuadraticConductor.quadratic_linearization_restrict
    F ν.character ψ.character ψ.conductor ψ.isConductor ν.conductor
    (d / 3 + 1) (d / 2 + 1) (by omega) (by omega) (by omega) c hco h2 hquad

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]
  (hchar : residueCharacteristic F = 3) (ht : ¬ 3 ∣ Module.finrank F T)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

local notation "ψT" => traceAddCharData F T ψ

include hchar ht hψ

/-- Tame induction in degree prime to three contributes a fourth root of unity. -/
theorem CubicInductionConstant.langlandsConstant_fourth :
    (langlandsConstant F T ψ : ℂ)^4 = 1 := by
  obtain ⟨ν,c,hd,hlin⟩ := exists_probe F hchar ψ hψ
  let μ := canonicalLocalQuasiCharData T (ν.character.compNorm : ContinuousQuasiChar T)
  let cT : Tˣ := Units.map (algebraMap F T).toMonoidHom c
  have hlinT : CubicWeil.Linearizes T ψT μ (cT:T) :=
    (TameQuadraticPullback.linearizes F T _ rfl hchar ht ψ hψ ν μ rfl (c:F) hlin).2
  have hψT := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  have hcharT : residueCharacteristic T = 3 := by
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
  obtain ⟨Γ'⟩ : Nonempty (AdmissibleGamma T μ ψT) := AdmissibleGamma.exists_admissible
  have h := restriction_line_square F T hchar ψ ν 1 hd c
    (of_linearizes F ψ ν _ hlin) ht (by decide) μ rfl Γ Γ' (1/2)
  have he : ((langlandsConstant F T ψ : ℂ) * lineEpsilon T μ ψT Γ' (1/2))^4 =
      (lineEpsilon F ν ψ Γ (1/2) ^ Module.finrank F T)^4 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, h]
  have hv : μ.character cT = ν.character c ^ Module.finrank F T := by
    change ν.character (normUnits F T cT) = _
    rw [← map_pow]
    apply congrArg ν.character
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact Algebra.norm_algebraMap (R:=F) (S:=T) (c:F)
  have hw : (ψT).character (cT:T) = ψ.character (c:F) ^ Module.finrank F T := by
    change ψ.character (Algebra.trace F T (algebraMap F T (c:F))) = _
    rw [Algebra.trace_algebraMap]
    exact AddChar.map_nsmul_eq_pow ψ.character.toAddChar _ _
  let a := (ν.character c : ℂ)⁻¹ * (ψ.character (c:F):ℂ)
  have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero (ν.character c).ne_zero)
    (ψ.character (c:F)).ne_zero
  have hval : (μ.character cT : ℂ)⁻¹ * ((ψT).character (cT:T) : ℂ) =
      a ^ Module.finrank F T := by
    rw [hv, hw, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← inv_pow, ← mul_pow]
  rw [mul_pow, lineEpsilon_fourth T hcharT ψT hψT μ cT hlinT Γ', hval,
    pow_right_comm (lineEpsilon F ν ψ Γ (1/2)), lineEpsilon_fourth F hchar ψ hψ ν c hlin Γ,
    pow_right_comm a] at he
  exact (mul_eq_right₀ (pow_ne_zero _ (pow_ne_zero _ ha))).mp he

/-- For representations irreducible on wild inertia the induction constant
disappears from the fourth power of the restriction identity. -/
theorem LocalWeil.restriction_fourth (V : FDRep ℂ (W F)) (hV : smooth F V)
    (hw : irreducibleOnWildInertia F V) (hr : 1 < Module.finrank ℂ V) (s : ℂ) :
    epsilon T (restrict F T V) ψT s ^ 4 = (epsilon F V ψ s ^ Module.finrank F T)^4 := by
  have h := restriction_square F T (by rwa [hchar]) ψ V hV hw hr s
  have hl := CubicInductionConstant.langlandsConstant_fourth F T hchar ht ψ hψ
  have hh : ((langlandsConstant F T ψ:ℂ) ^ Module.finrank ℂ V *
      epsilon T (restrict F T V) ψT s)^4 =
      (epsilon F V ψ s ^ Module.finrank F T)^4 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, pow_mul, h]
  rwa [mul_pow, pow_right_comm (langlandsConstant F T ψ:ℂ), hl, one_pow, one_mul] at hh

end GL3LLC
