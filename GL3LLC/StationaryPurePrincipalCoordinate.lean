import GL3LLC.StationaryPureCoefficientApproximation

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryPurePrincipalCoordinate

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.StationaryPureCoefficientApproximation

noncomputable section

set_option maxHeartbeats 2000000

def pureCoefficientRing (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (R : ℕ) (pi : ringOfIntegers E) (b : Fin (R + 1) → ResidueField E) :
    ringOfIntegers E :=
  ∑ i, teichmuller E (b i) * pi ^ (3 * i.val)

def pureCoefficientPowerSeries {k : Type*} [Field k]
    (R : ℕ) (b : Fin (R + 1) → k) : PowerSeries k :=
  ∑ i, PowerSeries.C (b i) * PowerSeries.X ^ (3 * i.val)

theorem residue_uniformizer_eq_zero
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    residueMap E pi = 0 := by
  rw [residueMap_eq_zero_iff, mem_lattice, ord_uniformizer E hpi]
  simp

theorem pureCoefficientRing_residue
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (R : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (b : Fin (R + 1) → ResidueField E) :
    residueMap E (pureCoefficientRing E R pi b) = b ⟨0, Nat.zero_lt_succ R⟩ := by
  classical
  simp only [pureCoefficientRing, map_sum, map_mul, map_pow,
    residueMap_teichmuller, residue_uniformizer_eq_zero E pi hpi]
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ R⟩]
  · simp
  · intro i hi hne
    have hi0 : i.val ≠ 0 := by intro h; apply hne; exact Fin.ext h
    simp [hi0]
  · simp

theorem pureCoefficientPowerSeries_constantCoeff
    {k : Type*} [Field k] (R : ℕ) (b : Fin (R + 1) → k) :
    PowerSeries.constantCoeff (pureCoefficientPowerSeries R b) =
      b ⟨0, Nat.zero_lt_succ R⟩ := by
  classical
  simp only [pureCoefficientPowerSeries, map_sum, map_mul, map_pow,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ R⟩]
  · simp
  · intro i hi hne
    have hi0 : i.val ≠ 0 := by intro h; apply hne; exact Fin.ext h
    simp [hi0]
  · simp

theorem pureCoefficientRing_isUnit
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (R : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (b : Fin (R + 1) → ResidueField E) (hb : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    IsUnit (pureCoefficientRing E R pi b) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change residueMap E (pureCoefficientRing E R pi b) ≠ 0
  rw [pureCoefficientRing_residue E R pi hpi b]
  exact hb

theorem pureCoefficientPowerSeries_isUnit
    {k : Type*} [Field k] (R : ℕ) (b : Fin (R + 1) → k)
    (hb : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    IsUnit (pureCoefficientPowerSeries R b) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, pureCoefficientPowerSeries_constantCoeff]
  exact isUnit_iff_ne_zero.mpr hb

theorem one_add_uniformizer_pow_mul_isUnit
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (n : ℕ) (hn : 0 < n) (q : ringOfIntegers E) :
    IsUnit (1 + pi ^ n * q) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change residueMap E (1 + pi ^ n * q) ≠ 0
  simp [residue_uniformizer_eq_zero E pi hpi, ne_of_gt hn]

theorem one_add_X_pow_mul_isUnit
    {k : Type*} [Field k] (n : ℕ) (hn : 0 < n) (q : PowerSeries k) :
    IsUnit (1 + PowerSeries.X ^ n * q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [ne_of_gt hn]

/-- Coordinates of inverse units follow from the multiplicative maps. -/
theorem unit_inverse_coordinate
    {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
    (f : A →+* T) (g : B →+* T) (u : Aˣ) (v : Bˣ)
    (h : f (u : A) = g (v : B)) :
    f ((u⁻¹ : Aˣ) : A) = g ((v⁻¹ : Bˣ) : B) := by
  have hu : Units.map f.toMonoidHom u = Units.map g.toMonoidHom v := Units.ext h
  exact congrArg Units.val (congrArg Inv.inv hu)

theorem principal_ratio_coordinate
    {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
    (f : A →+* T) (g : B →+* T) (x : A) (y : B) (hxy : f x = g y)
    (u u' : Aˣ) (v v' : Bˣ)
    (hu : f (u : A) = g (v : B)) (hu' : f (u' : A) = g (v' : B)) (n : ℕ) :
    f (1 + x ^ n * ((u : A) * ((u'⁻¹ : Aˣ) : A))) =
      g (1 + y ^ n * ((v : B) * ((v'⁻¹ : Bˣ) : B))) := by
  simp only [map_add, map_one, map_mul, map_pow, hxy, hu,
    unit_inverse_coordinate f g u' v' hu']

theorem truncatedDVREquiv_pureCoefficientRing
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (R : ℕ) (b : Fin (R + 1) → ResidueField E) :
    truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (pureCoefficientRing E R pi b)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
        (pureCoefficientPowerSeries R b) := by
  simp only [pureCoefficientRing, pureCoefficientPowerSeries, map_sum, map_mul, map_pow]
  simp_rw [truncatedDVREquiv_teichmuller, truncatedDVREquiv_uniformizer]

theorem exists_principal_ratio_units
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (n : ℕ) (hn : 0 < n)
    (A B : (ringOfIntegers E)ˣ) (a b : (PowerSeries (ResidueField E))ˣ)
    (hA : truncatedDVREquiv E e he h3 N hN hNe pi hpi
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
        (A : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N) (a : PowerSeries (ResidueField E)))
    (hB : truncatedDVREquiv E e he h3 N hN hNe pi hpi
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
        (B : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N) (b : PowerSeries (ResidueField E))) :
    ∃ (u : (ringOfIntegers E)ˣ) (v : (PowerSeries (ResidueField E))ˣ),
      (u : ringOfIntegers E) = 1 + pi ^ n *
        ((A : ringOfIntegers E) * ((B⁻¹ : (ringOfIntegers E)ˣ) : ringOfIntegers E)) ∧
      (v : PowerSeries (ResidueField E)) = 1 + PowerSeries.X ^ n *
        ((a : PowerSeries (ResidueField E)) *
          ((b⁻¹ : (PowerSeries (ResidueField E))ˣ) : PowerSeries (ResidueField E))) ∧
      truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (u : ringOfIntegers E)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (v : PowerSeries (ResidueField E)) := by
  let hu := one_add_uniformizer_pow_mul_isUnit E pi hpi n hn
    ((A : ringOfIntegers E) * ((B⁻¹ : (ringOfIntegers E)ˣ) : ringOfIntegers E))
  let hv := one_add_X_pow_mul_isUnit n hn
    ((a : PowerSeries (ResidueField E)) *
      ((b⁻¹ : (PowerSeries (ResidueField E))ˣ) : PowerSeries (ResidueField E)))
  refine ⟨hu.unit, hv.unit, hu.unit_spec, hv.unit_spec, ?_⟩
  rw [hu.unit_spec, hv.unit_spec]
  exact principal_ratio_coordinate
    ((truncatedDVREquiv E e he h3 N hN hNe pi hpi).toRingHom.comp
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)))
    (Ideal.Quotient.mk (truncationIdeal (ResidueField E) N))
    pi PowerSeries.X (truncatedDVREquiv_uniformizer E e he h3 N hN hNe pi hpi)
    A B a b hA hB n

theorem ratio_gap_identity
    {K : Type*} [Field K] (g A B : K) (hg : g ≠ 0) (hA : A ≠ 0)
    (l r : ℕ) (hrl : r ≤ l) :
    g ^ (l - r) * (B / A) = (B / g ^ r) / (A / g ^ l) := by
  have hp : g ^ (l - r) * g ^ r = g ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hrl]
  field_simp [hg, hA]
  rw [← hp]
  ring

theorem pureCoefficientValue_eq_div
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (R d : ℕ) (pi : ringOfIntegers E)
    (hpi : (pi : E) ≠ 0) (b : Fin (R + 1) → ResidueField E) :
    pureCoefficientValue E d pi b =
      (pureCoefficientRing E R pi b : E) / (pi : E) ^ (3 * d) := by
  classical
  simp only [pureCoefficientValue, pureCoefficientRing]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hexp : 3 * ((i.val : ℤ) - (d : ℤ)) =
      ((3 * i.val : ℕ) : ℤ) - ((3 * d : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ hpi]
  simp only [zpow_natCast, mul_div_assoc]

theorem pureCoefficientPowerSeries_coe
    {k : Type*} [Field k] (R : ℕ) (b : Fin (R + 1) → k) :
    ((pureCoefficientPowerSeries R b : PowerSeries k) : k⸨X⸩) =
      ∑ i : Fin (R + 1), HahnSeries.single ((3 * i.val : ℕ) : ℤ) (b i) := by
  simp only [pureCoefficientPowerSeries, map_sum, map_mul,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

theorem formal_monomial_eq_div
    {k : Type*} [Field k] (m : ℕ) (a : k) :
    GL3LLC.FormalResidue.monomial (m : ℤ) a =
      ((PowerSeries.C a : PowerSeries k) : k⸨X⸩) /
        (HahnSeries.single (1 : ℤ) (1 : k)) ^ m := by
  simp [GL3LLC.FormalResidue.monomial, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, div_eq_mul_inv, HahnSeries.single_pow,
    HahnSeries.inv_single, HahnSeries.single_mul_single]

theorem cube_eq_pureCoefficientPowerSeries_div
    {k : Type*} [Field k] (R d : ℕ) (b : Fin (R + 1) → k) (C : k⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) :
    C ^ 3 = ((pureCoefficientPowerSeries R b : PowerSeries k) : k⸨X⸩) /
      (HahnSeries.single (1 : ℤ) (1 : k)) ^ (3 * d) := by
  apply (eq_div_iff (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero))).2
  rw [hC, Finset.sum_mul, pureCoefficientPowerSeries_coe]
  apply Finset.sum_congr rfl
  intro i hi
  have hpow : (HahnSeries.single (1 : ℤ) (1 : k)) ^ (3 * d) =
      HahnSeries.single ((3 * d : ℕ) : ℤ) 1 := by simp [HahnSeries.single_pow]
  rw [hpow, HahnSeries.single_mul_single, mul_one]
  apply congrArg (fun n : ℤ => HahnSeries.single n (b i))
  omega

theorem principal_ratio_field_value
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (pi : ringOfIntegers E) (n : ℕ)
    (A B u : (ringOfIntegers E)ˣ)
    (hu : (u : ringOfIntegers E) = 1 + pi ^ n *
      ((A : ringOfIntegers E) * ((B⁻¹ : (ringOfIntegers E)ˣ) : ringOfIntegers E))) :
    (u : E) = 1 + (pi : E) ^ n * ((A : E) / (B : E)) := by
  have h := congrArg (ringOfIntegers E).subtype hu
  simpa only [map_add, map_one, map_mul, map_pow, map_units_inv,
    Subring.subtype_apply, div_eq_mul_inv] using h

theorem principal_ratio_laurent_value
    {k : Type*} [Field k] (n : ℕ) (A B v : (PowerSeries k)ˣ)
    (hv : (v : PowerSeries k) = 1 + PowerSeries.X ^ n *
      ((A : PowerSeries k) * ((B⁻¹ : (PowerSeries k)ˣ) : PowerSeries k))) :
    ((v : PowerSeries k) : k⸨X⸩) = 1 +
      (HahnSeries.single (1 : ℤ) (1 : k)) ^ n *
        (((A : PowerSeries k) : k⸨X⸩) / ((B : PowerSeries k) : k⸨X⸩)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ k) hv
  simpa only [map_add, map_one, map_mul, map_pow, map_units_inv,
    HahnSeries.ofPowerSeries_X, div_eq_mul_inv] using h

theorem exists_pure_coefficient_unit_coordinates
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (R : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0) (b : Fin (R + 1) → ResidueField E)
    (hb : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    ∃ (A B : (ringOfIntegers E)ˣ) (Ap Bp : (PowerSeries (ResidueField E))ˣ),
      (A : ringOfIntegers E) = teichmuller E a ∧
      (B : ringOfIntegers E) = pureCoefficientRing E R pi b ∧
      (Ap : PowerSeries (ResidueField E)) = PowerSeries.C a ∧
      (Bp : PowerSeries (ResidueField E)) = pureCoefficientPowerSeries R b ∧
      truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (A : ringOfIntegers E)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (Ap : PowerSeries (ResidueField E)) ∧
      truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (B : ringOfIntegers E)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (Bp : PowerSeries (ResidueField E)) := by
  let A := teichmullerUnits E (Units.mk0 a ha)
  let Ap := Units.map (PowerSeries.C (R := ResidueField E)).toMonoidHom (Units.mk0 a ha)
  let hB := pureCoefficientRing_isUnit E R pi hpi b hb
  let hBp := pureCoefficientPowerSeries_isUnit R b hb
  refine ⟨A, hB.unit, Ap, hBp.unit, rfl, hB.unit_spec, rfl, hBp.unit_spec, ?_, ?_⟩
  · exact truncatedDVREquiv_teichmuller E e he h3 N hN hNe pi hpi a
  · rw [hB.unit_spec, hBp.unit_spec]
    exact truncatedDVREquiv_pureCoefficientRing E e he h3 N hN hNe pi hpi R b

/-- Below `m/3`, the pure-model principal factor and the formal factor
have the same coordinate at every permitted precision `N`. -/
theorem exists_low_pure_principal_coordinate
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (m d R : ℕ) (hcase : 3 * d < m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0) (b : Fin (R + 1) → ResidueField E)
    (hb : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) (C : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) :
    ∃ (u : (ringOfIntegers E)ˣ) (v : (PowerSeries (ResidueField E))ˣ),
      (u : E) = 1 + pureCoefficientValue E d pi b /
        ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) ∧
      ((v : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩) =
        1 + C ^ 3 / GL3LLC.FormalResidue.monomial (m : ℤ) a ∧
      truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (u : ringOfIntegers E)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (v : PowerSeries (ResidueField E)) := by
  obtain ⟨A, B, Ap, Bp, hAr, hBr, hAp, hBp, hAc, hBc⟩ :=
    exists_pure_coefficient_unit_coordinates E e he h3 N hN hNe R pi hpi a ha b hb
  obtain ⟨u, v, hu, hv, hcoord⟩ := exists_principal_ratio_units
    E e he h3 N hN hNe pi hpi (m - 3 * d) (by omega) B A Bp Ap hBc hAc
  have hArF := congrArg (fun x : ringOfIntegers E => (x : E)) hAr
  have hBrF := congrArg (fun x : ringOfIntegers E => (x : E)) hBr
  have hA0 : (teichmuller E a : E) ≠ 0 := by
    rw [← hArF]
    exact_mod_cast A.ne_zero
  have huF := principal_ratio_field_value E pi (m - 3 * d) B A u hu
  rw [hArF, hBrF,
    ratio_gap_identity (pi : E) (teichmuller E a : E)
      (pureCoefficientRing E R pi b : E) hpi.ne_zero hA0 m (3 * d) (by omega),
    ← pureCoefficientValue_eq_div E R d pi hpi.ne_zero b] at huF
  have hbeta : (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) =
      (teichmuller E a : E) / (pi : E) ^ m := by
    simp [zpow_neg, div_eq_mul_inv]
  rw [← hbeta] at huF
  have hvL := principal_ratio_laurent_value (m - 3 * d) Bp Ap v hv
  rw [hAp, hBp] at hvL
  have hAp0 : ((PowerSeries.C a : PowerSeries (ResidueField E)) :
      (ResidueField E)⸨X⸩) ≠ 0 := by
    simpa only [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply] using
      (HahnSeries.single_ne_zero ha : HahnSeries.single (0 : ℤ) a ≠ 0)
  rw [ratio_gap_identity (HahnSeries.single (1 : ℤ) (1 : ResidueField E))
    ((PowerSeries.C a : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩)
    ((pureCoefficientPowerSeries R b : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩)
    (HahnSeries.single_ne_zero one_ne_zero) hAp0 m (3 * d) (by omega),
    ← cube_eq_pureCoefficientPowerSeries_div R d b C hC,
    ← formal_monomial_eq_div m a] at hvL
  exact ⟨u, v, huF, hvL, hcoord⟩

/-- Above `m/3`, the reciprocal pure-model principal factor has the same
coordinate as its formal counterpart at every permitted precision `N`. -/
theorem exists_high_pure_principal_coordinate
    (E : Type*) [Field E] [CharZero E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (m d R : ℕ) (hcase : m < 3 * d)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (a : ResidueField E) (ha : a ≠ 0) (b : Fin (R + 1) → ResidueField E)
    (hb : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) (C : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) :
    ∃ (u : (ringOfIntegers E)ˣ) (v : (PowerSeries (ResidueField E))ˣ),
      (u : E) = 1 + ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) /
        pureCoefficientValue E d pi b ∧
      ((v : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩) =
        1 + GL3LLC.FormalResidue.monomial (m : ℤ) a / C ^ 3 ∧
      truncatedDVREquiv E e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (u : ringOfIntegers E)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (v : PowerSeries (ResidueField E)) := by
  obtain ⟨A, B, Ap, Bp, hAr, hBr, hAp, hBp, hAc, hBc⟩ :=
    exists_pure_coefficient_unit_coordinates E e he h3 N hN hNe R pi hpi a ha b hb
  obtain ⟨u, v, hu, hv, hcoord⟩ := exists_principal_ratio_units
    E e he h3 N hN hNe pi hpi (3 * d - m) (by omega) A B Ap Bp hAc hBc
  have hArF := congrArg (fun x : ringOfIntegers E => (x : E)) hAr
  have hBrF := congrArg (fun x : ringOfIntegers E => (x : E)) hBr
  have hB0 : (pureCoefficientRing E R pi b : E) ≠ 0 := by
    rw [← hBrF]
    exact_mod_cast B.ne_zero
  have huF := principal_ratio_field_value E pi (3 * d - m) A B u hu
  rw [hArF, hBrF,
    ratio_gap_identity (pi : E) (pureCoefficientRing E R pi b : E)
      (teichmuller E a : E) hpi.ne_zero hB0 (3 * d) m (by omega),
    ← pureCoefficientValue_eq_div E R d pi hpi.ne_zero b] at huF
  have hbeta : (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) =
      (teichmuller E a : E) / (pi : E) ^ m := by
    simp [zpow_neg, div_eq_mul_inv]
  rw [← hbeta] at huF
  have hvL := principal_ratio_laurent_value (3 * d - m) Ap Bp v hv
  rw [hAp, hBp] at hvL
  have hBp0 : ((pureCoefficientPowerSeries R b : PowerSeries (ResidueField E)) :
      (ResidueField E)⸨X⸩) ≠ 0 := by
    rw [← hBp]
    simpa only [map_zero] using
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).ne_iff.mpr Bp.ne_zero
  rw [ratio_gap_identity (HahnSeries.single (1 : ℤ) (1 : ResidueField E))
    ((pureCoefficientPowerSeries R b : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩)
    ((PowerSeries.C a : PowerSeries (ResidueField E)) : (ResidueField E)⸨X⸩)
    (HahnSeries.single_ne_zero one_ne_zero) hBp0 (3 * d) m (by omega),
    ← cube_eq_pureCoefficientPowerSeries_div R d b C hC,
    ← formal_monomial_eq_div m a] at hvL
  exact ⟨u, v, huF, hvL, hcoord⟩

end
end GL3LLC.StationaryPurePrincipalCoordinate
