import GL3LLC.CubicTwistResidue

/-!
# Cubing the rank-one factor of a wild twist

For the very same coefficient c as in the cubic stationary calculation,
evaluate the rank-one local constant over F. Cubing the normalized sum
gives the scalar Gaussian in the comparison formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicScalarTwist

open CubicResidueData CubicTwistResidue StationaryGaussianFactor

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem deltaFinite_wild
    (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (d : ℕ) (hd : 0 < d) (hcond : nu.conductor = d + 1)
    (c : Fˣ) (hc : ord F (c : F) = ((-(d : ℤ)) : WithTop ℤ))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu.character u = psi.character ((c : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (Gamma : AdmissibleGamma F nu psi) :
    deltaFinite nu psi Gamma =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) *
        stationaryGaussian F psi rho d (c : F) := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have hlarge : 1 < nu.conductor := by omega
  have hc' : ord F (c : F) = ((-((nu.conductor : ℤ) + psi.conductor)) : WithTop ℤ) := by
    rw [hc, hcond, hpsi]
    norm_cast
    omega
  rcases Nat.even_or_odd d with heven | hodd
  · rw [stationaryGaussian_of_even F psi rho heven]
    obtain ⟨r, hr⟩ := heven
    have hquad : ∀ u : Fˣ, u ∈ unitFiltration F r →
        nu.character u = psi.character ((c : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) :=
      fun u hu => hnu u (unitFiltration_antitone F (by omega) hu)
    have hρ := ord_uniformizer F hrho
    have hρ0 : (rho : F) ≠ 0 := (ord_ne_top_iff F).1 (by rw [hρ]; simp)
    let v := (Units.mk0 (rho : F) hρ0) ^ r
    have hv : ord F (v : F) = ((r : ℤ) : WithTop ℤ) := by
      change ord F ((rho : F) ^ r) = _
      rw [ord_pow, hρ]
      norm_cast
      simp
    have hsq : (v : F) ^ 2 = (rho : F) ^ d := by
      change ((rho : F) ^ r) ^ 2 = _
      rw [← pow_mul]
      congr 1
      omega
    simpa only [hsq] using StationaryOddLocalConstant.deltaFinite_eq_quadratic_odd
      F nu psi r (by omega) hlarge c hc' h2 hquad Gamma v hv
  · rw [stationaryGaussian_of_odd F psi rho hodd, mul_one]
    obtain ⟨r, hr⟩ := hodd
    have hlinear := StationaryQuadraticConductor.quadratic_linearization_restrict
      F nu.character psi.character psi.conductor psi.isConductor nu.conductor
      (d / 3 + 1) (r + 1) (by omega) (by omega) (by omega) (c : F) hc' h2 hnu
    exact StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even
      F nu psi (r + 1) (by omega) hlarge c hc' hlinear Gamma

theorem stationaryGaussian_cube
    (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (d : ℕ) (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F)) :
    letI := residueFieldFintype F
    stationaryGaussian F psi rho d c ^ 3 =
      if Even (3 * d) then CubicQuadraticGauss.G (ResidueField F)
        (basePsi F psi hpsi) (residueMap F (leadingUnit F rho hrho d c hc))
      else 1 := by
  letI := residueFieldFintype F
  letI : CharP (ResidueField F) 3 := by
    have h : ringChar (ResidueField F) = 3 := hchar
    exact h ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  have hpar : Even (3 * d) ↔ Even d := by
    rw [Nat.even_mul, or_iff_right (by decide : ¬ Even (3 : ℕ))]
  rcases Nat.even_or_odd d with heven | hodd
  · rw [if_pos (hpar.mpr heven)]
    have h2 : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have hlead (z : ResidueField F) :
        (psi.character ((teichmuller F z : F) * (rho : F) ^ (-(0 : ℤ))) : ℂ) =
          basePsi F psi hpsi (1 * z) := by
      simpa using basePsi_normalization F psi hpsi z
    obtain ⟨a, ha, _, hne, _, hg⟩ :=
      StationaryGaussianResidue.exists_stationaryGaussian_residue F psi 0 d (Nat.zero_le _)
        (by simpa using heven) (by simpa using hpsi) rho hrho h2
        (CubicDiscriminantCharacter.residue_char_ne_two F hchar)
        (basePsi F psi hpsi) 1 hlead c hc
    have ha' : leadingUnit F rho hrho d c hc = a := Subtype.ext ha.symm
    have hgauss : stationaryGaussian F psi rho d c =
        CubicQuadraticGauss.G (ResidueField F) (basePsi F psi hpsi) (residueMap F a / 2) := by
      simpa only [Nat.sub_zero, one_mul, CubicQuadraticGauss.G, residueCard] using hg
    rw [ha', hgauss]
    exact CubicQuadraticGauss.G_div_two_cube (ResidueField F) (basePsi F psi hpsi)
      (basePsi_ne_one F psi hpsi) _ hne
  · rw [if_neg (mt hpar.mp (Nat.not_even_iff_odd.mpr hodd)), stationaryGaussian_of_odd F psi rho hodd, one_pow]

/-- The exact scalar factor in eq:general-automorphic-scalar at the
central point, with the mixed-characteristic trace contribution. -/
theorem scalar_identity
    (hchar : residueCharacteristic F = 3)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (d : ℕ) (hd : 0 < d) (hcond : nu.conductor = d + 1)
    (c : Fˣ) (hc : ord F (c : F) = ((-(d : ℤ)) : WithTop ℤ))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu.character u = psi.character ((c : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (t : F) (p : Fˣ) (Gamma : AdmissibleGamma F nu psi) :
    letI := residueFieldFintype F
    (nu.character p : ℂ)⁻¹ * (psi.character (t + 3 * (c : F)) : ℂ) *
      (if Even (3 * d) then CubicQuadraticGauss.G (ResidueField F)
        (basePsi F psi hpsi) (residueMap F (leadingUnit F rho hrho d (c : F) hc))
       else 1) =
      (psi.character t : ℂ) * (nu.character (p / c ^ 3) : ℂ)⁻¹ *
        deltaFinite nu psi Gamma ^ 3 := by
  letI := residueFieldFintype F
  rw [← stationaryGaussian_cube F hchar psi hpsi d _ hc rho hrho,
    deltaFinite_wild F hchar psi hpsi nu d hd hcond c hc hnu rho hrho Gamma,
    show t + 3 * (c : F) = t + ((c : F) + c + c) by ring,
    ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul,
    ContinuousAddChar.map_add_eq_mul, div_eq_mul_inv, map_mul, map_inv, map_pow]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hne := (nu.character c).ne_zero
  have hp := (nu.character p).ne_zero
  field_simp

end GL3LLC.CubicScalarTwist
