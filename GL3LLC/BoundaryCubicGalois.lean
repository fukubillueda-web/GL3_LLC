import GL3LLC.DepressedBounds
import GL3LLC.CubicDiscriminantSquareClass

/-!
# The boundary cubic is Galois when its leading digit is a negative square

After dividing the minimal cubic by the known linear factor, the quadratic
discriminant has the square class of the negative lifted second coefficient.
Its two roots therefore lie in the cubic field as well.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.CubicParameter

open CubicResidueData CubicDiscriminantSquareClass

private theorem split_cubic_of_discriminant {L : Type} [Field L] [CharZero L]
    (b t s n : L) (hrel : b^3 + s*b - t*b^2 = n)
    (hsq : IsSquare (t^2 + 2*t*b - 3*b^2 - 4*s)) :
    (X^3 + C s * X - C t * X^2 - C n).Splits := by
  obtain ⟨q, hq⟩ := (isSquare_iff_exists_sq _).mp hsq
  let a := (t - b + q) / 2
  let c := (t - b - q) / 2
  have hsum : a + c = t - b := by unfold a c; ring
  have hprod : a * c = b^2 - t*b + s := by
    unfold a c
    linear_combination hq / 4
  have hfac : (X - C a) * (X - C c) =
      X^2 - C (t - b) * X + C (b^2 - t*b + s) := by
    rw [← hsum, ← hprod, map_add, map_mul]
    ring
  have heq : X^3 + C s * X - C t * X^2 - C n =
      (X - C b) * ((X - C a) * (X - C c)) := by
    rw [hfac, ← hrel]
    simp only [map_sub, map_add, map_pow, map_mul]
    ring
  rw [heq]
  exact (Splits.X_sub_C b).mul ((Splits.X_sub_C a).mul (Splits.X_sub_C c))

section Square

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharP (ResidueField L) 3]

private theorem isSquare_of_close (a b : L) (r : ℤ)
    (hb : ord L b = (r : WithTop ℤ)) (he : a - b ∈ lattice L (r + 1))
    (hsq : IsSquare b) : IsSquare a := by
  have hb0 : b ≠ 0 := (ord_ne_top_iff L).mp (by rw [hb]; exact WithTop.coe_ne_top)
  have hd : a / b - 1 ∈ lattice L 1 := by
    rw [div_sub_one hb0, div_mem_lattice_iff L b _ r 1 hb]
    exact he
  have ha : a / b ∈ lattice L 0 := by
    have h1 : (1:L) ∈ lattice L 0 := by simp
    simpa only [sub_add_cancel] using
      add_mem_lattice L (lattice_antitone L (by decide : (0:ℤ) ≤ 1) hd) h1
  let u : ringOfIntegers L := ⟨a / b, (ord_nonneg_iff_mem_integer L _).mp ha⟩
  have hu : residueMap L u = 1 := by
    rw [← map_one (residueMap L), residueMap_eq_residueMap_iff]
    exact hd
  obtain ⟨v, hv⟩ := exists_square_of_residue_one L (by rw [ringChar.eq _ 3]; decide) u hu
  have heq : a = v^2 * b := (div_eq_iff hb0).mp hv.symm
  rw [heq]
  exact (IsSquare.sq v).mul hsq

private theorem neg_liftSecond_square (h : ℕ) (hev : Even h) (ϖ : ringOfIntegers L)
    (y : ResidueField L) (hy : y ≠ 0) (hsq : IsSquare (-y)) :
    IsSquare (-liftSecond h ϖ y) := by
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hr : residueMap L (-teichmuller L y) = residueMap L (teichmuller L z ^ 2) := by
    rw [map_neg, map_pow, residueMap_teichmuller, residueMap_teichmuller, hz]
  obtain ⟨v, _, hv⟩ := exists_square_factor_of_residue_eq L
    (by rw [ringChar.eq _ 3]; decide) _ _ hr (by rw [map_neg, residueMap_teichmuller]; simpa)
  rw [liftSecond, ← neg_mul, zpow_neg, zpow_natCast]
  apply IsSquare.mul _ (hev.isSquare_pow (ϖ : L)).inv
  rw [Subring.coe_neg, Subring.coe_pow] at hv
  rw [hv, ← mul_pow]
  exact IsSquare.sq _

end Square

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (D : CubicParameter F m)

private theorem scalar_mem_three {t : F} {r : ℤ} (ht : t ∈ lattice F r) :
    algebraMap F D.E t ∈ lattice D.E (3*r) := by
  rw [mem_lattice, ord_algebraMap, ramification_three F D.E D.degree D.res]
  have h := nsmul_le_nsmul_right ((mem_lattice F).mp ht) 3
  rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h
  exact h

private theorem quadratic_discriminant_close
    (h : ℕ) (hm : m = 2*h) (e : ℤ) (he : ord F (3:F) = (e : WithTop ℤ))
    (hlt : (h:ℤ) < 3*e) (ht : D.tr ∈ lattice F ((1-(h:ℤ)+2)/3))
    (s : F) (hsec : D.second - s ∈ lattice F (1-(h:ℤ))) :
    (algebraMap F D.E D.tr)^2 + 2 * algebraMap F D.E D.tr * D.β - 3 * D.β^2 -
        4 * algebraMap F D.E D.second - (4 * algebraMap F D.E (-s)) ∈
      lattice D.E (-3*(h:ℤ)+1) := by
  have ht' := D.scalar_mem_three ht
  have hb : D.β ∈ lattice D.E (-(m:ℤ)) := (mem_lattice D.E).mpr D.beta_order.ge
  have htwo : (2:D.E) ∈ lattice D.E 0 := by
    rw [mem_lattice]
    exact (ord_nonneg_iff_mem_integer D.E _).mpr (by norm_num)
  have hfour : (4:D.E) ∈ lattice D.E 0 := by
    rw [mem_lattice]
    exact (ord_nonneg_iff_mem_integer D.E _).mpr (by norm_num)
  have h3 : 3 * D.β^2 ∈ lattice D.E (-3*(h:ℤ)+1) := by
    rw [mem_lattice, D.three_beta_sq e he, WithTop.coe_le_coe]
    omega
  have h1 := lattice_antitone D.E (show -3*(h:ℤ)+1 ≤ _ by omega)
    (mul_mem_lattice D.E ht' ht')
  have h2 := lattice_antitone D.E (show -3*(h:ℤ)+1 ≤ _ by omega)
    (mul_mem_lattice D.E (mul_mem_lattice D.E htwo ht') hb)
  have h4 := lattice_antitone D.E (show -3*(h:ℤ)+1 ≤ _ by omega)
    (mul_mem_lattice D.E hfour (D.scalar_mem_three hsec))
  convert sub_mem_lattice D.E (sub_mem_lattice D.E (add_mem_lattice D.E h1 h2) h3) h4 using 1
  rw [map_neg, map_sub]
  ring

/-- A square quadratic discriminant suffices, since the parameter is a
generator and its minimal polynomial then splits in the same field. -/
theorem galois_of_quadratic_discriminant [CharZero F] (hp : ¬ 3 ∣ m)
    (hsq : IsSquare ((algebraMap F D.E D.tr)^2 +
      2 * algebraMap F D.E D.tr * D.β - 3 * D.β^2 - 4 * algebraMap F D.E D.second)) :
    IsGalois F D.E := by
  letI := D.char_zero
  haveI : IsSplittingField F D.E (minpoly F D.β) := by
    constructor
    · rw [D.minpoly_cubic hp]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, map_C, map_X]
      exact split_cubic_of_discriminant _ _ _ _ (D.cubic_relation hp) hsq
    · apply top_unique
      rw [← (D.minimal hp).1]
      apply Algebra.adjoin_mono
      exact Set.singleton_subset_iff.mpr (mem_rootSet.mpr
        ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval F _⟩)
  letI := Normal.of_isSplittingField (E := D.E) (minpoly F D.β)
  exact IsGalois.mk

/-- The cyclicity criterion for the normalized boundary cubic. -/
theorem boundary_galois [CharZero F] [CharP (ResidueField F) 3]
    (h : ℕ) (hev : Even h) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
    (e : ℤ) (he : ord F (3:F) = (e : WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
    (ht : D.tr ∈ lattice F ((1-(h:ℤ)+2)/3))
    (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
    (y : ResidueField F) (hy : y ≠ 0) (hsq : IsSquare (-y))
    (hsec : D.second - liftSecond h ϖ y ∈ lattice F (1-(h:ℤ))) :
    IsGalois F D.E := by
  letI := D.residue_three (ringChar.eq _ 3)
  have h2 : ord D.E (2:D.E) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic D.E (j := 2) (by decide)
      (by rw [show residueCharacteristic D.E = 3 from ringChar.eq _ 3]; decide)
  have h4 : (4:D.E) = 2^2 := by norm_num
  have hs : ord F (liftSecond h ϖ y) = ((-(h:ℤ) : ℤ) : WithTop ℤ) :=
    StationaryActualBetaOrder.teichmuller_uniformizer_zpow_order F h ϖ hϖ y hy
  have hlead : ord D.E (4 * algebraMap F D.E (-liftSecond h ϖ y)) =
      ((-3*(h:ℤ) : ℤ) : WithTop ℤ) := by
    rw [h4, ord_mul, ord_pow, h2, smul_zero, zero_add, ord_algebraMap,
      ramification_three F D.E D.degree D.res, ord_neg, hs, ← WithTop.coe_nsmul,
      nsmul_eq_mul, WithTop.coe_eq_coe]
    ring
  apply D.galois_of_quadratic_discriminant hp
  apply isSquare_of_close _ _ _ hlead (D.quadratic_discriminant_close h hm e he hlt ht _ hsec)
  rw [h4]
  exact (IsSquare.sq _).mul (IsSquare.map (algebraMap F D.E)
    (neg_liftSecond_square h hev ϖ y hy hsq))

end GL3LLC.CubicParameter
