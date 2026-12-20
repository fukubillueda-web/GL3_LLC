import GL3LLC.Trusted
import GL3LLC.Section13
import GL3LLC.TruncatedCorrection
import GL3LLC.CubicDifferent
import GL3LLC.CorrectionFieldJets
import LanglandsFirstMainLemma.LocalField.UnitFiltration

open scoped PowerSeries LaurentSeries
open LanglandsFirstMainLemma
open Polynomial

namespace GL3LLC.LocalCorrectionCharacter

open GL3LLC.TruncatedCorrection
open GL3LLC.CorrectionCharacter
open GL3LLC.CubicDifferent

/-- Powers of the maximal ideal agree with the valuation lattices at integral
depth.  This connects the finite quotient used below with the manuscript unit
filtration. -/
theorem mem_maximalIdeal_pow_iff_mem_lattice
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (r : ℕ) (x : ringOfIntegers K) :
    x ∈ IsLocalRing.maximalIdeal (ringOfIntegers K) ^ r ↔
      (x : K) ∈ lattice K (r : ℤ) := by
  obtain ⟨pi, hpi⟩ := exists_ord_eq K 1
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff K).1 (by simp [hpi])
  have hpiint : pi ∈ ringOfIntegers K :=
    (mem_lattice_zero_iff K).1 (by rw [mem_lattice, hpi]; simp)
  let pi0 : ringOfIntegers K := ⟨pi, hpiint⟩
  have hpiu : (ValuativeRel.valuation K).IsUniformizer (pi0 : K) :=
    (ord_eq_one_iff_isUniformizer K pi).1 hpi
  have hmax : IsLocalRing.maximalIdeal (ringOfIntegers K) = Ideal.span {pi0} :=
    hpiu.is_generator
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : (y : K) ∈ lattice K 0 :=
      (mem_lattice_zero_iff K).2 y.property
    have hpow : (pi0 : K) ^ r ∈ lattice K (r : ℤ) := by
      rw [mem_lattice, ord_pow, hpi]
      simp
    rw [hy]
    simpa [add_comm, mul_comm] using mul_mem_lattice K hy0 hpow
  · intro hx
    have hpiuz : (ValuativeRel.valuation K).IsUniformizer pi := hpiu
    rw [lattice_eq_uniformizer_zpow_smul K hpiuz (r : ℤ)] at hx
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    let y0 : ringOfIntegers K := ⟨y, (mem_lattice_zero_iff K).1 hy⟩
    refine ⟨y0, ?_⟩
    apply Subtype.ext
    simpa [pi0, y0, smul_eq_mul, mul_comm] using hxy.symm

/- The integral algebra map transports the finite base quotient to the
   extension quotient at the expected ramification-scaled precision. -/
theorem map_base_maximalIdeal_pow_of_ramification_three
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (hram : ramificationIndex F E = 3)
    (L N : ℕ) (hLN : 3 * L ≥ N)
    (x : ringOfIntegers F)
    (hx : x ∈ IsLocalRing.maximalIdeal (ringOfIntegers F) ^ L) :
    algebraMap (ringOfIntegers F) (ringOfIntegers E) x ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
  apply (mem_maximalIdeal_pow_iff_mem_lattice E N _).2
  have hxlat : (x : F) ∈ lattice F (L : ℤ) :=
    (mem_maximalIdeal_pow_iff_mem_lattice F L x).1 hx
  rw [mem_lattice] at hxlat ⊢
  have hxf : ((L : ℤ) : WithTop ℤ) ≤ ord F (x : F) := hxlat
  have hmapord :
      ord E (algebraMap F E (x : F)) =
        ramificationIndex F E • ord F (x : F) :=
    ord_algebraMap F E (x : F)
  have hmapord' :
      ((L : ℤ) : WithTop ℤ) + (L : ℤ) + (L : ℤ) ≤
        ord E (algebraMap F E (x : F)) := by
    rw [hmapord, hram]
    have htop2 := add_le_add hxf hxf
    have htop := add_le_add htop2 hxf
    simpa [three_nsmul, add_assoc] using htop
  have hN' : ((N : ℤ) : WithTop ℤ) ≤
      ((L : ℤ) : WithTop ℤ) + (L : ℤ) + (L : ℤ) := by
    have hLN' : N ≤ L + L + L := by omega
    exact_mod_cast hLN'
  have hmapordN : ((N : ℤ) : WithTop ℤ) ≤
      ord E (algebraMap F E (x : F)) :=
    hN'.trans hmapord'
  simpa only [Valuation.HasExtension.val_algebraMap] using hmapordN

/-- Shared witness for the classical truncated-DVR coordinate theorem. -/
noncomputable def truncatedDVRCoordinateWitness
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :=
  GL3LLC.truncated_teichmuller_uniformizer_equiv_three
    K e he h3 N hNpos hN pi hpi

/-- The chosen standard truncated-DVR coordinate equivalence.  Its existence
is the classical input recorded in `Trusted.lean`; all uses below are proved
from its two coordinate identities. -/
noncomputable def truncatedDVREquiv
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    (ringOfIntegers K ⧸
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) ≃+*
      (PowerSeries (ResidueField K) ⧸
        truncationIdeal (ResidueField K) N) := by
  exact Classical.choose
    (truncatedDVRCoordinateWitness K e he h3 N hNpos hN pi hpi)

theorem truncatedDVREquiv_teichmuller
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (z : ResidueField K) :
    truncatedDVREquiv K e he h3 N hNpos hN pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
          (teichmuller K z)) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField K) N)
        (PowerSeries.C z) := by
  unfold truncatedDVREquiv
  change
    (Classical.choose
      (truncatedDVRCoordinateWitness K e he h3 N hNpos hN pi hpi))
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
          (teichmuller K z)) =
      Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries (ResidueField K)) ^ N})
        (PowerSeries.C z)
  exact
    (Classical.choose_spec
      (truncatedDVRCoordinateWitness K e he h3 N hNpos hN pi hpi)).1 z

theorem truncatedDVREquiv_uniformizer
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    truncatedDVREquiv K e he h3 N hNpos hN pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) pi) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField K) N)
        PowerSeries.X := by
  unfold truncatedDVREquiv
  change
    (Classical.choose
      (truncatedDVRCoordinateWitness K e he h3 N hNpos hN pi hpi))
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) pi) =
      Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries (ResidueField K)) ^ N})
        PowerSeries.X
  exact
    (Classical.choose_spec
      (truncatedDVRCoordinateWitness K e he h3 N hNpos hN pi hpi)).2

/- A finite residue polynomial has the expected Teichmüller/uniformizer
   coordinates in the truncated quotient. -/
noncomputable def ringPolynomialOfPolynomial
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (N : ℕ) (pi : ringOfIntegers K) (p : Polynomial (ResidueField K)) :
    ringOfIntegers K :=
  ∑ i ∈ Finset.range N, teichmuller K (p.coeff i) * pi ^ i

theorem truncatedDVREquiv_ringPolynomialOfPolynomial
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (p : Polynomial (ResidueField K)) (hp : p.natDegree < N) :
    truncatedDVREquiv K e he h3 N hN hNe pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
          (ringPolynomialOfPolynomial K N pi p)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) N)
        (p : PowerSeries (ResidueField K)) := by
  classical
  unfold ringPolynomialOfPolynomial
  rw [map_sum]
  rw [map_sum]
  simp only [map_mul, map_pow]
  simp_rw [truncatedDVREquiv_teichmuller, truncatedDVREquiv_uniformizer]
  rw [p.as_sum_range_C_mul_X_pow' hp]
  have hpPS :
      ((∑ i ∈ Finset.range N,
          Polynomial.C (p.coeff i) * Polynomial.X ^ i :
          Polynomial (ResidueField K)) : PowerSeries (ResidueField K)) =
        ∑ i ∈ Finset.range N,
          PowerSeries.C (p.coeff i) * PowerSeries.X ^ i := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hpPS, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxlt : x < N := Finset.mem_range.mp hx
  simp [hxlt]

theorem powerSeries_quotient_eq_trunc
    (k : Type*) [Field k] (N : ℕ) (hN : 0 < N)
    (v : (PowerSeries k)ˣ) :
    Ideal.Quotient.mk (truncationIdeal k N) (v : PowerSeries k) =
      Ideal.Quotient.mk (truncationIdeal k N)
        (PowerSeries.trunc N (v : PowerSeries k) : PowerSeries k) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change (v : PowerSeries k) -
      (PowerSeries.trunc N (v : PowerSeries k) : PowerSeries k) ∈
    Ideal.span {(PowerSeries.X : PowerSeries k) ^ N}
  rw [Ideal.mem_span_singleton]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro m hm
  rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm]
  simp

/- The extension-coordinate polynomial obtained by replacing the base
   uniformizer with the cube of the extension uniformizer. -/
noncomputable def dilatedRingPolynomial
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [ValuativeRel E]
    [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (L : ℕ) (pi : ringOfIntegers E)
    (p : Polynomial (ResidueField F)) : ringOfIntegers E :=
  ∑ i ∈ Finset.range L,
    teichmuller E (extensionResidueMap F E (p.coeff i)) * pi ^ (3 * i)

theorem truncatedDVREquiv_dilatedRingPolynomial
    (F E : Type*) [Field F] [Field E]
    [CharZero E]
    [ValuativeRel F] [ValuativeRel E]
    [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (eE : ℤ) (heE : 0 < eE)
    (h3E : ord E (3 : E) = (eE : WithTop ℤ))
    (N L : ℕ) (hN : 0 < N) (hNE : (N : ℤ) ≤ eE)
    (hLi : ∀ i < L, 3 * i < N)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (p : Polynomial (ResidueField F)) :
    truncatedDVREquiv E eE heE h3E N hN hNE pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (dilatedRingPolynomial F E L pi p)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
        (∑ i ∈ Finset.range L,
          PowerSeries.C (extensionResidueMap F E (p.coeff i)) *
            PowerSeries.X ^ (3 * i)) := by
  classical
  unfold dilatedRingPolynomial
  rw [map_sum]
  rw [map_sum]
  simp only [map_mul, map_pow]
  simp_rw [truncatedDVREquiv_teichmuller, truncatedDVREquiv_uniformizer]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxlt : 3 * x < N := hLi x (Finset.mem_range.mp hx)
  simp [hxlt]

/- In characteristic three, the coefficientwise cube of a finite polynomial
   has precisely the dilated exponents used by the norm comparison. -/
def polynomialFrobeniusThree
    (A : Type*) [CommRing A] [CharP A 3] : A →+* A where
  toFun x := x ^ 3
  map_one' := by simp
  map_mul' x y := by simp [mul_pow]
  map_zero' := by simp
  map_add' x y := by
    have hthree : (3 : A) = 0 := CharP.cast_eq_zero A 3
    ring_nf
    simp [hthree]

theorem polynomial_sum_cube_char_three
    (k : Type*) [Field k] [CharP k 3]
    (L : ℕ) (r : Fin L → k) :
    (∑ i : Fin L, Polynomial.C (r i) * Polynomial.X ^ (i : ℕ)) ^ 3 =
      ∑ i : Fin L, Polynomial.C ((r i) ^ 3) *
        Polynomial.X ^ (3 * (i : ℕ)) := by
  let F := polynomialFrobeniusThree (Polynomial k)
  have hsum := map_sum F (s := Finset.univ) (fun i : Fin L =>
    Polynomial.C (r i) * Polynomial.X ^ (i : ℕ))
  change F (∑ i : Fin L, Polynomial.C (r i) * Polynomial.X ^ (i : ℕ)) = _
  rw [hsum]
  simp only [map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [F]
  change (Polynomial.C (r i)) ^ 3 * (Polynomial.X ^ 3) ^ (i : ℕ) =
    (Polynomial.C (r i)) ^ 3 * Polynomial.X ^ (3 * (i : ℕ))
  rw [pow_mul]

theorem powerSeries_finset_monomial_isUnit
    {k : Type*} [Field k] (L : ℕ) (hL : 0 < L) (r : Fin L → k)
    (hr0 : r ⟨0, hL⟩ ≠ 0) :
    IsUnit (∑ i : Fin L,
      PowerSeries.C (r i) * PowerSeries.X ^ (i : ℕ) :
        PowerSeries k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
  rw [Finset.sum_eq_single ⟨0, hL⟩]
  · simpa using hr0
  · intro i hi hne
    have hi0 : (i : ℕ) ≠ 0 := by
      intro hi0
      apply hne
      apply Fin.ext
      exact hi0
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hnot : (0 : ℕ) ≠ (i : ℕ) := by
      intro hzero
      exact hi0 hzero.symm
    simp [hnot]
  · intro hzero
    exact False.elim (hzero (Finset.mem_univ _))

theorem powerSeries_sum_cube_char_three
    (k : Type*) [Field k] [CharP k 3]
    (L : ℕ) (r : Fin L → k) :
    (∑ i : Fin L, PowerSeries.C (r i) * PowerSeries.X ^ (i : ℕ)) ^ 3 =
      ∑ i : Fin L, PowerSeries.C ((r i) ^ 3) *
        PowerSeries.X ^ (3 * (i : ℕ)) := by
  let F : PowerSeries k →+* PowerSeries k := {
    toFun := fun x => x ^ 3
    map_one' := by simp
    map_mul' := by intro x y; simp [mul_pow]
    map_zero' := by simp
    map_add' := by
      intro x y
      have hthree : (3 : PowerSeries k) = 0 := by
        calc
          (3 : PowerSeries k) = algebraMap k (PowerSeries k) (3 : k) :=
            (map_natCast (algebraMap k (PowerSeries k)) 3).symm
          _ = 0 := by
            have hk : (3 : k) = 0 := CharP.cast_eq_zero k 3
            calc
              algebraMap k (PowerSeries k) (3 : k) =
                  algebraMap k (PowerSeries k) 0 := congrArg _ hk
              _ = 0 := map_zero _
      ring_nf
      simp [hthree]
  }
  have hsum := map_sum F (s := Finset.univ) (fun i : Fin L =>
    PowerSeries.C (r i) * PowerSeries.X ^ (i : ℕ))
  change F (∑ i : Fin L,
    PowerSeries.C (r i) * PowerSeries.X ^ (i : ℕ)) = _
  rw [hsum]
  simp only [map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [F, polynomialFrobeniusThree]
  change (PowerSeries.C (r i)) ^ 3 * (PowerSeries.X ^ 3) ^ (i : ℕ) =
    (PowerSeries.C (r i)) ^ 3 * PowerSeries.X ^ (3 * (i : ℕ))
  rw [pow_mul]

theorem powerSeries_range_monomial_isUnit
    {k : Type*} [Field k] (L : ℕ) (hL : 0 < L) (r : ℕ → k)
    (hr0 : r 0 ≠ 0) :
    IsUnit (∑ i ∈ Finset.range L,
      PowerSeries.C (r i) * PowerSeries.X ^ i : PowerSeries k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
  rw [Finset.sum_eq_single 0]
  · simpa using hr0
  · intro i hi hne
    have hi0 : i ≠ 0 := hne
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hnot : (0 : ℕ) ≠ i := by
      intro hzero
      exact hi0 hzero.symm
    simp [hnot]
  · intro hzero
    exact False.elim (hzero (Finset.mem_range.mpr hL))

theorem powerSeries_range_sum_cube_char_three
    (k : Type*) [Field k] [CharP k 3]
    (L : ℕ) (r : ℕ → k) :
    (∑ i ∈ Finset.range L,
      PowerSeries.C (r i) * PowerSeries.X ^ i : PowerSeries k) ^ 3 =
      ∑ i ∈ Finset.range L,
        PowerSeries.C ((r i) ^ 3) * PowerSeries.X ^ (3 * i) := by
  let F : PowerSeries k →+* PowerSeries k := {
    toFun := fun x => x ^ 3
    map_one' := by simp
    map_mul' := by intro x y; simp [mul_pow]
    map_zero' := by simp
    map_add' := by
      intro x y
      have hthree : (3 : PowerSeries k) = 0 := by
        calc
          (3 : PowerSeries k) = algebraMap k (PowerSeries k) (3 : k) :=
            (map_natCast (algebraMap k (PowerSeries k)) 3).symm
          _ = 0 := by
            have hk : (3 : k) = 0 := CharP.cast_eq_zero k 3
            calc
              algebraMap k (PowerSeries k) (3 : k) =
                  algebraMap k (PowerSeries k) 0 := congrArg _ hk
              _ = 0 := map_zero _
      ring_nf
      simp [hthree]
  }
  have hsum := map_sum F (s := Finset.range L) (fun i : ℕ =>
    PowerSeries.C (r i) * PowerSeries.X ^ i)
  change F (∑ i ∈ Finset.range L,
    PowerSeries.C (r i) * PowerSeries.X ^ i) = _
  rw [hsum]
  simp only [map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [F]
  rw [pow_mul]

theorem algebraMap_ringPolynomial_sub_dilated_mem
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [ValuativeRel E]
    [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (L N : ℕ) (rho : ringOfIntegers F) (pi : ringOfIntegers E)
    (p : Polynomial (ResidueField F))
    (hteich : ∀ z : ResidueField F,
      algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z) =
        teichmuller E (extensionResidueMap F E z))
    (hrho : algebraMap (ringOfIntegers F) (ringOfIntegers E) rho - pi ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) :
    algebraMap (ringOfIntegers F) (ringOfIntegers E)
        (ringPolynomialOfPolynomial F L rho p) -
        dilatedRingPolynomial F E L pi p ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  have hrhoq :
      Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (algebraMap (ringOfIntegers F) (ringOfIntegers E) rho) =
        Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) (pi ^ 3) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hrho
  simp only [ringPolynomialOfPolynomial, dilatedRingPolynomial,
    map_sum, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hteich (p.coeff i)]
  rw [hrhoq, map_pow, pow_mul]

/-- Reduction of valuation-ring units to the finite truncated formal unit
group in the manuscript coordinates. -/
noncomputable def ringUnitToTruncatedFormal
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    (ringOfIntegers K)ˣ →*
      TruncatedPowerSeriesUnits (ResidueField K) N :=
  (truncatedUnitsEquivQuotientUnits (ResidueField K) N hNpos).symm.toMonoidHom.comp
    ((Units.map
      (truncatedDVREquiv K e he h3 N hNpos hN pi hpi).toMonoidHom).comp
      (Units.map
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)).toMonoidHom))

theorem ringUnitToTruncatedFormal_surjective
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    Function.Surjective
      (ringUnitToTruncatedFormal K e he h3 N hNpos hN pi hpi) := by
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N
  let E := truncatedUnitsEquivQuotientUnits
    (ResidueField K) N hNpos
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ringOfIntegers K) ∈ I := by
      rw [htop]
      trivial
    have hmax : (1 : ringOfIntegers K) ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) :=
      (Ideal.pow_le_self (Nat.ne_zero_of_lt hNpos)) h1
    exact (IsLocalRing.mem_maximalIdeal (1 : ringOfIntegers K)).mp hmax
      (isUnit_one : IsUnit (1 : ringOfIntegers K))
  letI : Nontrivial ((ringOfIntegers K) ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr hItop
  intro x
  let T := truncatedDVREquiv K e he h3 N hNpos hN pi hpi
  let y : ((ringOfIntegers K) ⧸ I)ˣ :=
    Units.map T.symm.toMonoidHom (E x)
  obtain ⟨u, hu⟩ :=
    IsLocalRing.surjective_units_map_of_local_ringHom
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Function.Surjective.isLocalHom
        (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
      y
  refine ⟨u, ?_⟩
  apply E.injective
  dsimp [E, ringUnitToTruncatedFormal]
  rw [MulEquiv.apply_symm_apply]
  change Units.map T.toMonoidHom
      (Units.map (Ideal.Quotient.mk I).toMonoidHom u) = E x
  rw [hu]
  dsimp [y, T]
  apply Units.ext
  change
    truncatedDVREquiv K e he h3 N hNpos hN pi hpi
        ((truncatedDVREquiv K e he h3 N hNpos hN pi hpi).symm
          (E x : PowerSeries (ResidueField K) ⧸
            truncationIdeal (ResidueField K) N)) =
      (E x : PowerSeries (ResidueField K) ⧸
        truncationIdeal (ResidueField K) N)
  exact (truncatedDVREquiv K e he h3 N hNpos hN pi hpi).apply_symm_apply _

theorem exists_ringPolynomial_congruent_to_unit
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hN : 0 < N) (hNe : (N : ℤ) ≤ e)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (u : (ringOfIntegers K)ˣ) :
    ∃ p : Polynomial (ResidueField K), p.natDegree < N ∧
      (u : ringOfIntegers K) - ringPolynomialOfPolynomial K N rho p ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N := by
  let E := truncatedUnitsEquivQuotientUnits
    (ResidueField K) N hN
  let x := ringUnitToTruncatedFormal K e he h3 N hN hNe rho hrho u
  obtain ⟨v, hv⟩ := quotientUnitsMap_surjective (ResidueField K) N hN (E x)
  have hx : x = QuotientGroup.mk'
      (truncatedUnitKernel (ResidueField K) N) v := by
    apply E.injective
    rw [← hv]
    rfl
  let p : Polynomial (ResidueField K) :=
    PowerSeries.trunc N (v : PowerSeries (ResidueField K))
  have hp : p.natDegree < N := by
    cases N with
    | zero => omega
    | succ n =>
        dsimp [p]
        simpa using
          (PowerSeries.natDegree_trunc_lt
            (v : PowerSeries (ResidueField K)) n)
  have hvp :
      Ideal.Quotient.mk (truncationIdeal (ResidueField K) N)
          (v : PowerSeries (ResidueField K)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) N)
          (p : PowerSeries (ResidueField K)) := by
    exact powerSeries_quotient_eq_trunc (ResidueField K) N hN v
  have hcoord :
      truncatedDVREquiv K e he h3 N hN hNe rho hrho
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) (u : ringOfIntegers K)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) N)
          (p : PowerSeries (ResidueField K)) := by
    have hxu := congrArg Units.val (congrArg E hx)
    dsimp [E, x, ringUnitToTruncatedFormal] at hxu
    rw [MulEquiv.apply_symm_apply] at hxu
    change
      truncatedDVREquiv K e he h3 N hN hNe rho hrho
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) (u : ringOfIntegers K)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField K) N)
          (v : PowerSeries (ResidueField K)) at hxu
    rw [hvp] at hxu
    exact hxu
  have hcoordp := truncatedDVREquiv_ringPolynomialOfPolynomial
    K e he h3 N hN hNe rho hrho p hp
  have hquot :
      Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) (u : ringOfIntegers K) =
        Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
          (ringPolynomialOfPolynomial K N rho p) := by
    apply (truncatedDVREquiv K e he h3 N hN hNe rho hrho).injective
    rw [hcoord, hcoordp]
  refine ⟨p, hp, ?_⟩
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hquot

theorem ringPolynomial_coeff_zero_ne_zero_of_unit_congruent
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (L : ℕ) (hL : 0 < L) (hLe : (L : ℤ) ≤ e)
    (rho : ringOfIntegers K)
    (hrho : (ValuativeRel.valuation K).IsUniformizer (rho : K))
    (u : (ringOfIntegers K)ˣ) (p : Polynomial (ResidueField K))
    (hcongr : (u : ringOfIntegers K) -
        ringPolynomialOfPolynomial K L rho p ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ L) :
    p.coeff 0 ≠ 0 := by
  have hrhomax : rho ∈ IsLocalRing.maximalIdeal (ringOfIntegers K) := by
    apply (mem_lattice_one_iff_mem_maximalIdeal K rho).1
    rw [mem_lattice, ord_uniformizer K hrho]
    simp
  have hresrho : residueMap K rho = 0 :=
    (residueMap_eq_zero_iff K rho).2
      ((mem_lattice_one_iff_mem_maximalIdeal K rho).2 hrhomax)
  have hdiffmax : (u : ringOfIntegers K) -
      ringPolynomialOfPolynomial K L rho p ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) :=
    (Ideal.pow_le_self (Nat.ne_zero_of_lt hL)) hcongr
  have hresdiff : residueMap K ((u : ringOfIntegers K) -
      ringPolynomialOfPolynomial K L rho p) = 0 :=
    (residueMap_eq_zero_iff K _).2
      ((mem_lattice_one_iff_mem_maximalIdeal K _).2 hdiffmax)
  have hresu : residueMap K (u : ringOfIntegers K) ≠ 0 := by
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (Units.isUnit u)
  have hpoly : residueMap K (ringPolynomialOfPolynomial K L rho p) =
      p.coeff 0 := by
    unfold ringPolynomialOfPolynomial
    rw [map_sum]
    simp only [map_mul, map_pow, residueMap_teichmuller]
    rw [Finset.sum_eq_single 0]
    · simp [hresrho]
    · intro i hi hne
      have hi0 : i ≠ 0 := hne
      simp [hresrho, hi0]
    · intro hzero
      exact False.elim (hzero (Finset.mem_range.mpr hL))
  have hres_eq : residueMap K (u : ringOfIntegers K) =
      residueMap K (ringPolynomialOfPolynomial K L rho p) := by
    apply sub_eq_zero.mp
    simpa [map_sub] using hresdiff
  rw [hpoly] at hres_eq
  intro hp0
  apply hresu
  rw [hres_eq, hp0]

/- The ring-unit character is introduced here so the finite-precision base
   transport theorem can use it without a forward reference. -/
noncomputable def ringUnitCorrectionCharacter
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    (ringOfIntegers K)ˣ →* ℂˣ :=
    (truncatedCorrectionCharacter Psi H n hH hHord).comp
      (ringUnitToTruncatedFormal K e he h3 (n + 1)
        (Nat.succ_pos n) hprec pi hpi)

/-- The concrete local principal unit used to witness exact depth. -/
theorem localPrincipalRing_isUnit
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (n : ℕ) (hn : 0 < n) (z : ResidueField K) :
    IsUnit (1 + teichmuller K z * pi ^ n : ringOfIntegers K) := by
  have hz0 :
      (teichmuller K z : K) ∈ lattice K 0 :=
    (mem_lattice_zero_iff K).2 (teichmuller K z).property
  have hpiN :
      (pi : K) ^ n ∈ lattice K (n : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer K hpi]
    simp
  have htN :
      (teichmuller K z : K) * (pi : K) ^ n ∈
        lattice K (n : ℤ) := by
    simpa using mul_mem_lattice K hz0 hpiN
  have ht1 :
      (teichmuller K z : K) * (pi : K) ^ n ∈ lattice K 1 :=
    lattice_antitone K (by omega) htN
  have ht :
      teichmuller K z * pi ^ n ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) :=
    (mem_lattice_one_iff_mem_maximalIdeal K
      (teichmuller K z * pi ^ n)).1 (by simpa using ht1)
  have hneg :
      -(teichmuller K z * pi ^ n) ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) :=
    (IsLocalRing.maximalIdeal (ringOfIntegers K)).neg_mem ht
  have hnon :
      -(teichmuller K z * pi ^ n) ∈ nonunits (ringOfIntegers K) := by
    exact (IsLocalRing.mem_maximalIdeal _).mp hneg
  have hunit :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
      (-(teichmuller K z * pi ^ n)) hnon
  simpa only [sub_neg_eq_add] using hunit

noncomputable def localPrincipalRingUnit
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (n : ℕ) (hn : 0 < n) (z : ResidueField K) :
    (ringOfIntegers K)ˣ :=
  (localPrincipalRing_isUnit K pi hpi n hn z).unit

@[simp] theorem localPrincipalRingUnit_val
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (n : ℕ) (hn : 0 < n) (z : ResidueField K) :
    (localPrincipalRingUnit K pi hpi n hn z : ringOfIntegers K) =
      1 + teichmuller K z * pi ^ n := by
  exact IsUnit.unit_spec (localPrincipalRing_isUnit K pi hpi n hn z)

theorem truncatedDVREquiv_principal
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (z : ResidueField K) :
    truncatedDVREquiv K e he h3 (n + 1) (Nat.succ_pos n) hprec pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1))
          (1 + teichmuller K z * pi ^ n)) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField K) (n + 1))
        (1 + PowerSeries.monomial n z) := by
  simp only [map_add, map_one, map_mul, map_pow]
  rw [truncatedDVREquiv_teichmuller,
    truncatedDVREquiv_uniformizer]
  rw [PowerSeries.monomial_eq_C_mul_X_pow]
  simp only [map_mul, map_pow]

theorem ringUnitToTruncatedFormal_principal
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (z : ResidueField K) :
    ringUnitToTruncatedFormal K e he h3 (n + 1)
        (Nat.succ_pos n) hprec pi hpi
        (localPrincipalRingUnit K pi hpi n hn z) =
      QuotientGroup.mk' (truncatedUnitKernel (ResidueField K) (n + 1))
        (principalPowerSeriesUnit n z hn) := by
  apply
    (truncatedUnitsEquivQuotientUnits
      (ResidueField K) (n + 1) (Nat.succ_pos n)).injective
  simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
  change
    (truncatedUnitsEquivQuotientUnits
      (ResidueField K) (n + 1) (Nat.succ_pos n))
        ((truncatedUnitsEquivQuotientUnits
          (ResidueField K) (n + 1) (Nat.succ_pos n)).symm
          (Units.map
            (truncatedDVREquiv K e he h3 (n + 1)
              (Nat.succ_pos n) hprec pi hpi).toMonoidHom
            (Units.map
              (Ideal.Quotient.mk
                (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1))).toMonoidHom
              (localPrincipalRingUnit K pi hpi n hn z)))) =
      (truncatedUnitsEquivQuotientUnits
        (ResidueField K) (n + 1) (Nat.succ_pos n))
        (QuotientGroup.mk' (truncatedUnitKernel (ResidueField K) (n + 1))
          (principalPowerSeriesUnit n z hn))
  rw [MulEquiv.apply_symm_apply]
  change
    Units.map
        (truncatedDVREquiv K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi).toMonoidHom
        (Units.map
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1))).toMonoidHom
          (localPrincipalRingUnit K pi hpi n hn z)) =
      (truncatedUnitsEquivQuotientUnits
        (ResidueField K) (n + 1) (Nat.succ_pos n))
        (QuotientGroup.mk' (truncatedUnitKernel (ResidueField K) (n + 1))
          (principalPowerSeriesUnit n z hn))
  change
    Units.map
        (truncatedDVREquiv K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi).toMonoidHom
        (Units.map
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1))).toMonoidHom
          (localPrincipalRingUnit K pi hpi n hn z)) =
      quotientUnitsMap (ResidueField K) (n + 1)
        (principalPowerSeriesUnit n z hn)
  apply Units.ext
  change
    truncatedDVREquiv K e he h3 (n + 1)
        (Nat.succ_pos n) hprec pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1))
          (localPrincipalRingUnit K pi hpi n hn z : ringOfIntegers K)) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField K) (n + 1))
        (principalPowerSeriesUnit n z hn : PowerSeries (ResidueField K))
  rw [localPrincipalRingUnit_val, principalPowerSeriesUnit_val,
    truncatedDVREquiv_principal K e he h3 n hn hprec pi hpi z]

/-- A valuation-ring unit which is one modulo the chosen precision maps to
the identity in the truncated formal unit group. -/
theorem ringUnitToTruncatedFormal_eq_one_of_sub_mem
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (u : (ringOfIntegers K)ˣ)
    (hu : (u : ringOfIntegers K) - 1 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) :
    ringUnitToTruncatedFormal K e he h3 N hNpos hN pi hpi u = 1 := by
  have hq :
      Units.map
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)).toMonoidHom u = 1 := by
    apply Units.ext
    change
      Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
        (u : ringOfIntegers K) = 1
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 hu
  rw [ringUnitToTruncatedFormal, MonoidHom.comp_apply, MonoidHom.comp_apply, hq]
  simp

theorem residueField_charP_three_of_ord_three_pos_aux
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ)) :
    CharP (ResidueField K) 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).2
  let x : ringOfIntegers K :=
    ⟨(3 : K), (mem_lattice_zero_iff K).1 (by
      rw [mem_lattice, h3]
      exact_mod_cast le_of_lt he)⟩
  have hx : (x : K) ∈ lattice K 1 := by
    change (3 : K) ∈ lattice K 1
    rw [mem_lattice, h3]
    exact_mod_cast he
  have hres : residueMap K x = 0 :=
    (residueMap_eq_zero_iff K x).2 hx
  have hx' : x = (3 : ringOfIntegers K) := by
    apply Subtype.ext
    rfl
  rw [hx'] at hres
  calc
    (3 : ResidueField K) = residueMap K (3 : ringOfIntegers K) :=
      (map_natCast (residueMap K) 3).symm
    _ = 0 := hres

/- In residue characteristic three, the finite correction character kills
cube classes.  The proof lifts a truncated unit to a power-series unit and
then applies the formal cube identity. -/
theorem ringUnitCorrectionCharacter_cube_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (ringOfIntegers K)ˣ) :
    ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord (u ^ 3) = 1 := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos_aux K e he h3
  let N := n + 1
  let E := truncatedUnitsEquivQuotientUnits
    (ResidueField K) N (Nat.succ_pos n)
  let x := ringUnitToTruncatedFormal K e he h3 N
    (Nat.succ_pos n) hprec pi hpi u
  obtain ⟨v, hv⟩ := quotientUnitsMap_surjective (ResidueField K) N
    (Nat.succ_pos n) (E x)
  have hx : x = QuotientGroup.mk'
      (truncatedUnitKernel (ResidueField K) N) v := by
    apply E.injective
    rw [← hv]
    rfl
  rw [ringUnitCorrectionCharacter, MonoidHom.comp_apply]
  have hpow : ringUnitToTruncatedFormal K e he h3 N
      (Nat.succ_pos n) hprec pi hpi (u ^ 3) = x ^ 3 := by
    dsimp [x, N]
    simp [ringUnitToTruncatedFormal]
  rw [hpow, hx, map_pow, truncatedCorrectionCharacter_mk,
    powerSeriesCorrectionCharacter_apply]
  let f : (ResidueField K)⸨X⸩ :=
    ((v : PowerSeries (ResidueField K)) : (ResidueField K)⸨X⸩)
  have hf : f ≠ 0 := by
    intro hf0
    apply Units.ne_zero v
    apply HahnSeries.ofPowerSeries_injective
      (Γ := ℤ) (R := ResidueField K)
    simpa [f] using hf0
  have hmul := correctionValue_mul Psi H f f hf hf
  have hmul2 := correctionValue_mul Psi H (f * f) f
    (mul_ne_zero hf hf) hf
  calc
    correctionValue Psi H f ^ 3 =
        correctionValue Psi H f * correctionValue Psi H f *
          correctionValue Psi H f := by simp [pow_three, mul_assoc]
    _ = correctionValue Psi H (f * f) * correctionValue Psi H f := by
      rw [hmul]
    _ = correctionValue Psi H ((f * f) * f) := hmul2.symm
    _ = 1 := by
      simpa [f, pow_three, mul_assoc] using
        (correctionValue_cube_one Psi H f)

/- A unit which is congruent to a cube beyond the pole of the correction
character has trivial transported correction value.  This is the local
finite-precision form of the manuscript's base-unit argument. -/
set_option maxHeartbeats 800000 in
theorem ringUnitCorrectionCharacter_eq_one_of_close_to_cube
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u v : (ringOfIntegers K)ˣ)
    (hclose : (u : ringOfIntegers K) - (v : ringOfIntegers K) ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)) :
    ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u = 1 := by
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)
  have hq :
      Units.map (Ideal.Quotient.mk I).toMonoidHom u =
        Units.map (Ideal.Quotient.mk I).toMonoidHom (v ^ 3) := by
    apply Units.ext
    change Ideal.Quotient.mk I (u : ringOfIntegers K) =
      Ideal.Quotient.mk I ((v : ringOfIntegers K) ^ 3)
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hclose
  have hmap :
      ringUnitToTruncatedFormal K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi u =
        ringUnitToTruncatedFormal K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi (v ^ 3) := by
    simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
    rw [hq]
  rw [ringUnitCorrectionCharacter, MonoidHom.comp_apply, hmap, map_pow]
  simpa [ringUnitCorrectionCharacter, MonoidHom.comp_apply] using
    (ringUnitCorrectionCharacter_cube_one
      K e he h3 pi hpi Psi H n hn hprec hH hHord v)

/-- The transported correction character is trivial on units congruent to one
modulo the precision p^(n+1). -/
theorem unitGroupCorrectionCharacter_eq_one_of_base_polynomial
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [ValuativeRel E]
    [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (eF eE : ℤ) (heF : 0 < eF) (heE : 0 < eE)
    (h3F : ord F (3 : F) = (eF : WithTop ℤ))
    (h3E : ord E (3 : E) = (eE : WithTop ℤ))
    (hram : ramificationIndex F E = 3)
    (N L : ℕ) (hN : 0 < N) (hNE : (N : ℤ) ≤ eE)
    (hL : 0 < L) (hLe : (L : ℤ) ≤ eF) (h3L : N ≤ 3 * L)
    (hLi : ∀ i < L, 3 * i < N)
    (rho : ringOfIntegers F) (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hteich : ∀ z : ResidueField F,
      algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z) =
        teichmuller E (extensionResidueMap F E z))
    (hrhoE : algebraMap (ringOfIntegers F) (ringOfIntegers E) rho - pi ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩) (n : ℕ) (hn : 0 < n)
    (hNn : N = n + 1)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ eE)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (uF : (ringOfIntegers F)ˣ)
    (p : Polynomial (ResidueField F)) (hp : p.natDegree < L)
    (hp0 : p.coeff 0 ≠ 0)
    (hbase : (uF : ringOfIntegers F) -
        ringPolynomialOfPolynomial F L rho p ∈
      IsLocalRing.maximalIdeal (ringOfIntegers F) ^ L) :
    ringUnitCorrectionCharacter E eE heE h3E pi hpi Psi H n hn
      hprec hH hHord
      (Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom uF) = 1 := by
  classical
  let uE : (ringOfIntegers E)ˣ :=
    Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom uF
  let alg := algebraMap (ringOfIntegers F) (ringOfIntegers E)
  have hmapbase := map_base_maximalIdeal_pow_of_ramification_three
    F E hram L N h3L
      ((uF : ringOfIntegers F) - ringPolynomialOfPolynomial F L rho p) hbase
  have hmapbase' : alg (uF : ringOfIntegers F) -
      alg (ringPolynomialOfPolynomial F L rho p) ∈
        IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
    simpa [alg, map_sub] using hmapbase
  have hpoly := algebraMap_ringPolynomial_sub_dilated_mem
    F E L N rho pi p hteich hrhoE
  let d := dilatedRingPolynomial F E L pi p
  have hclose : (alg (uF : ringOfIntegers F) - d : ringOfIntegers E) ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
    have hadd :
        (alg (uF : ringOfIntegers F) - alg (ringPolynomialOfPolynomial F L rho p)) +
            (alg (ringPolynomialOfPolynomial F L rho p) - d) ∈
          IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N :=
      add_mem hmapbase' (by simpa [d] using hpoly)
    convert hadd using 1 <;> ring
  have hclose' : (uE : ringOfIntegers E) - d ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
    simpa [uE, alg] using hclose
  have hcharE : CharP (ResidueField E) 3 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).2
    let z : ringOfIntegers E :=
      ⟨(3 : E), (mem_lattice_zero_iff E).1 (by
        rw [mem_lattice, h3E]
        exact_mod_cast le_of_lt heE)⟩
    have hz : (z : E) ∈ lattice E 1 := by
      change (3 : E) ∈ lattice E 1
      rw [mem_lattice, h3E]
      exact_mod_cast heE
    have hres : residueMap E z = 0 := (residueMap_eq_zero_iff E z).2 hz
    have hz' : z = (3 : ringOfIntegers E) := by
      apply Subtype.ext
      rfl
    rw [hz'] at hres
    calc
      (3 : ResidueField E) = residueMap E (3 : ringOfIntegers E) :=
        (map_natCast (residueMap E) 3).symm
      _ = 0 := hres
  letI : CharP (ResidueField E) 3 := hcharE
  have hcubeSurj : Function.Surjective (fun z : ResidueField E => z ^ 3) := by
    apply Finite.surjective_of_injective
    intro x y hxy
    change x ^ 3 = y ^ 3 at hxy
    have hthree : (3 : ResidueField E) = 0 := CharP.cast_eq_zero _ 3
    have hzero : (x - y) ^ 3 = 0 := by
      calc
        (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
          ring_nf
          simp [hthree]
        _ = 0 := by rw [hxy]; simp
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
  choose r hr using fun i : ℕ => hcubeSurj
    (extensionResidueMap F E (p.coeff i))
  have hp0map : extensionResidueMap F E (p.coeff 0) ≠ 0 := by
    intro hzero
    apply hp0
    apply (extensionResidueMap F E).injective
    simpa using hzero
  have hr0 : r 0 ≠ 0 := by
    intro hrzero
    apply hp0map
    rw [← hr 0, hrzero]
    simp
  let Q : PowerSeries (ResidueField E) :=
    ∑ i ∈ Finset.range L, PowerSeries.C (r i) * PowerSeries.X ^ i
  have hQunit : IsUnit Q := by
    simpa [Q] using powerSeries_range_monomial_isUnit L hL r hr0
  let q : (PowerSeries (ResidueField E))ˣ := hQunit.unit
  have hqval : (q : PowerSeries (ResidueField E)) = Q := IsUnit.unit_spec hQunit
  let EU := truncatedUnitsEquivQuotientUnits (ResidueField E) N hN
  let x : TruncatedPowerSeriesUnits (ResidueField E) N :=
    EU.symm (quotientUnitsMap (ResidueField E) N q)
  obtain ⟨vE, hvE⟩ := ringUnitToTruncatedFormal_surjective
    E eE heE h3E N hN hNE pi hpi x
  have hformal : ringUnitToTruncatedFormal E eE heE h3E N hN hNE pi hpi uE = x ^ 3 := by
    apply EU.injective
    dsimp [EU, x, ringUnitToTruncatedFormal]
    rw [MulEquiv.apply_symm_apply, map_pow, MulEquiv.apply_symm_apply]
    apply Units.ext
    change truncatedDVREquiv E eE heE h3E N hN hNE pi hpi
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N)
          (uE : ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
        ((q : PowerSeries (ResidueField E)) ^ 3)
    have hqclose :
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) (uE : ringOfIntegers E) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) d :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hclose'
    rw [hqclose]
    rw [truncatedDVREquiv_dilatedRingPolynomial F E eE heE h3E N L hN hNE hLi pi hpi p]
    calc
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (∑ i ∈ Finset.range L,
            PowerSeries.C (extensionResidueMap F E (p.coeff i)) *
              PowerSeries.X ^ (3 * i)) =
        Ideal.Quotient.mk (truncationIdeal (ResidueField E) N)
          (∑ i ∈ Finset.range L, PowerSeries.C ((r i) ^ 3) *
            PowerSeries.X ^ (3 * i)) := by
          apply congrArg (fun z => Ideal.Quotient.mk (truncationIdeal (ResidueField E) N) z)
          apply Finset.sum_congr rfl
          intro i hi
          have hri := hr i
          change r i ^ 3 = extensionResidueMap F E (p.coeff i) at hri
          rw [← hri]
      _ = Ideal.Quotient.mk (truncationIdeal (ResidueField E) N) (Q ^ 3) := by
          dsimp [Q]
          rw [powerSeries_range_sum_cube_char_three]
  have hformal' : ringUnitToTruncatedFormal E eE heE h3E N hN hNE pi hpi uE =
      ringUnitToTruncatedFormal E eE heE h3E N hN hNE pi hpi (vE ^ 3) := by
    rw [hformal, ← hvE]
    simp [ringUnitToTruncatedFormal]
  have hquot :
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) (uE : ringOfIntegers E) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) ((vE : ringOfIntegers E) ^ 3) := by
    have hT := congrArg EU hformal'
    dsimp [EU, ringUnitToTruncatedFormal] at hT
    simp only [MulEquiv.apply_symm_apply] at hT
    have hTval := congrArg Units.val hT
    change (truncatedDVREquiv E eE heE h3E N hN hNE pi hpi)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) (uE : ringOfIntegers E)) =
      (truncatedDVREquiv E eE heE h3E N hN hNE pi hpi)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N) ((vE : ringOfIntegers E) ^ 3)) at hTval
    exact (truncatedDVREquiv E eE heE h3E N hN hNE pi hpi).injective hTval
  have hclosecube : (uE : ringOfIntegers E) - (vE : ringOfIntegers E) ^ 3 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hquot
  exact ringUnitCorrectionCharacter_eq_one_of_close_to_cube
    E eE heE h3E pi hpi Psi H n hn hprec hH hHord uE vE
      (by simpa [uE, hNn] using hclosecube)

theorem ringUnitCorrectionCharacter_eq_one_of_sub_mem
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (ringOfIntegers K)ˣ)
    (hu : (u : ringOfIntegers K) - 1 ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)) :
    ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u = 1 := by
  rw [ringUnitCorrectionCharacter, MonoidHom.comp_apply,
    ringUnitToTruncatedFormal_eq_one_of_sub_mem
      K e he h3 (n + 1) (Nat.succ_pos n) hprec pi hpi u hu]
  simp

/- The finite transported character is independent of the chosen unit lift
   modulo the correction-character precision. -/
theorem ringUnitCorrectionCharacter_eq_of_sub_mem
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u v : (ringOfIntegers K)ˣ)
    (huv : (u : ringOfIntegers K) - (v : ringOfIntegers K) ∈
      IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)) :
    ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u =
      ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
        hprec hH hHord v := by
  let I := IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)
  have hq :
      Units.map (Ideal.Quotient.mk I).toMonoidHom u =
        Units.map (Ideal.Quotient.mk I).toMonoidHom v := by
    apply Units.ext
    change Ideal.Quotient.mk I (u : ringOfIntegers K) =
      Ideal.Quotient.mk I (v : ringOfIntegers K)
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 huv
  have hmap :
      ringUnitToTruncatedFormal K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi u =
        ringUnitToTruncatedFormal K e he h3 (n + 1)
          (Nat.succ_pos n) hprec pi hpi v := by
    simp only [ringUnitToTruncatedFormal, MonoidHom.comp_apply]
    rw [hq]
  simp only [ringUnitCorrectionCharacter, MonoidHom.comp_apply]
  rw [hmap]


/-- Equivalent character on the local-field unit group U^0. -/
noncomputable def unitGroupCorrectionCharacter
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    unitGroup K →* ℂˣ :=
    (ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord).comp
    (unitGroupMulEquivRingOfIntegers K).toMonoidHom

/- A unit-group version of the finite-precision cube argument.  This is the
   local form used when a base-field unit is identified with a cube modulo the
   correction-character precision. -/
theorem unitGroupCorrectionCharacter_eq_one_of_close_to_cube
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u v : unitGroup K)
    (hclose :
      (unitGroupMulEquivRingOfIntegers K u : ringOfIntegers K) -
          (unitGroupMulEquivRingOfIntegers K v : ringOfIntegers K) ^ 3 ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u = 1 := by
  let uO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K u
  let vO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K v
  have hring := ringUnitCorrectionCharacter_eq_one_of_close_to_cube
    K e he h3 pi hpi Psi H n hn hprec hH hHord uO vO (by
      simpa [uO, vO] using hclose)
  rw [unitGroupCorrectionCharacter, MonoidHom.comp_apply]
  simpa [uO] using hring

/- The same lift-independence statement on the actual local unit group. -/
theorem unitGroupCorrectionCharacter_eq_of_sub_mem
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u v : unitGroup K)
    (huv :
      (unitGroupMulEquivRingOfIntegers K u : ringOfIntegers K) -
          (unitGroupMulEquivRingOfIntegers K v : ringOfIntegers K) ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1)) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u =
      unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
        hprec hH hHord v := by
  let uO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K u
  let vO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K v
  have heq := ringUnitCorrectionCharacter_eq_of_sub_mem
    K e he h3 pi hpi Psi H n hn hprec hH hHord uO vO (by
      simpa [uO, vO] using huv)
  simp only [unitGroupCorrectionCharacter, MonoidHom.comp_apply]
  simpa [uO, vO] using heq

theorem unitGroupCorrectionCharacter_cube_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : unitGroup K) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord (u ^ 3) = 1 := by
  let uO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K u
  have hring := ringUnitCorrectionCharacter_cube_one
    K e he h3 pi hpi Psi H n hn hprec hH hHord uO
  rw [unitGroupCorrectionCharacter, MonoidHom.comp_apply]
  change ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
    hprec hH hHord (unitGroupMulEquivRingOfIntegers K (u ^ 3)) = 1
  rw [map_pow]
  change ringUnitCorrectionCharacter K e he h3 pi hpi Psi H n hn
    hprec hH hHord (uO ^ 3) = 1
  exact hring

/-- The actual local correction character is trivial on the manuscript
filtration layer U^(n+1). -/
theorem unitGroupCorrectionCharacter_eq_one_of_mem_unitFiltration
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : unitGroup K)
    (hu : (u : Kˣ) ∈ unitFiltration K (n + 1)) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord u = 1 := by
  let uO : (ringOfIntegers K)ˣ :=
    unitGroupMulEquivRingOfIntegers K u
  have hlat :
      ((u : Kˣ) : K) - 1 ∈ lattice K ((n + 1 : ℕ) : ℤ) :=
    (mem_unitFiltration_succ_iff_sub_mem_lattice K n (u : Kˣ)).1 hu
  have hsub :
      (uO : ringOfIntegers K) - 1 ∈
        IsLocalRing.maximalIdeal (ringOfIntegers K) ^ (n + 1) := by
    apply
      (mem_maximalIdeal_pow_iff_mem_lattice K (n + 1)
        ((uO : ringOfIntegers K) - 1)).2
    change
      ((u : Kˣ) : K) - 1 ∈ lattice K ((n + 1 : ℕ) : ℤ)
    exact hlat
  rw [unitGroupCorrectionCharacter, MonoidHom.comp_apply]
  exact
    ringUnitCorrectionCharacter_eq_one_of_sub_mem
      K e he h3 pi hpi Psi H n hn hprec hH hHord uO hsub

/- The explicit principal-unit evaluation also transports through the actual
   local unit group.  This is the local form of the manuscript's leading-unit
   formula, before specializing the formal coefficient H. -/
theorem unitGroupCorrectionCharacter_principal_value
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : ResidueField K) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord
      ((unitGroupMulEquivRingOfIntegers K).symm
        (localPrincipalRingUnit K pi hpi n hn z)) =
      correctionValue Psi H (principalUnit (n : ℤ) z) := by
  let uO : (ringOfIntegers K)ˣ :=
    localPrincipalRingUnit K pi hpi n hn z
  let u : unitGroup K :=
    (unitGroupMulEquivRingOfIntegers K).symm uO
  have hEquiv : unitGroupMulEquivRingOfIntegers K u = uO := by
    dsimp [u]
    exact (unitGroupMulEquivRingOfIntegers K).apply_symm_apply uO
  have hEquiv' :
      (unitGroupMulEquivRingOfIntegers K).toMonoidHom u = uO := hEquiv
  rw [unitGroupCorrectionCharacter, MonoidHom.comp_apply, hEquiv',
    ringUnitCorrectionCharacter, MonoidHom.comp_apply,
    ringUnitToTruncatedFormal_principal
      K e he h3 n hn hprec pi hpi z,
    truncatedCorrectionCharacter_principal Psi H n hn hH hHord z]

/- A strict-range norm error of order at least `w` is an actual principal
   unit at every correction depth `n` with `n+1 <= w`.  This is the local
   valuation bridge used below for the cubic norm/uniformizer calculation. -/
theorem unitGroup_of_order_one_error
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (w n : ℕ) (hn : 0 < n) (hnw : n + 1 ≤ w)
    (x : K)
    (hbound : ((w : ℤ) : WithTop ℤ) ≤ ord K (x - 1)) :
    ∃ u : unitGroup K,
      (u : Kˣ) = Units.mk0 x (by
        intro hx
        have hminus : x - 1 = -(1 : K) := by rw [hx]; ring
        have hpos : (0 : WithTop ℤ) < ord K (x - 1) := by
          have hwpos : (0 : ℕ) < w := by omega
          have hwtop : (0 : WithTop ℤ) < (w : ℤ) := by
            exact_mod_cast (show (0 : ℤ) < w by exact_mod_cast hwpos)
          exact lt_of_lt_of_le hwtop hbound
        rw [hminus, ord_neg, ord_one] at hpos
        exact (lt_irrefl (0 : WithTop ℤ)) hpos)
      ∧ (u : Kˣ) ∈ unitFiltration K (n + 1) := by
  have hwpos : (0 : ℤ) < w := by omega
  have hwtop : (0 : WithTop ℤ) < (w : ℤ) := by exact_mod_cast hwpos
  have hpos : (0 : WithTop ℤ) < ord K (x - 1) :=
    lt_of_lt_of_le hwtop hbound
  have hx : x ≠ 0 := by
    intro hx
    have hminus : x - 1 = -(1 : K) := by rw [hx]; ring
    rw [hminus, ord_neg, ord_one] at hpos
    exact (lt_irrefl (0 : WithTop ℤ)) hpos
  have hneq : ord K (x - 1) ≠ ord K (1 : K) := by
    intro heq
    rw [ord_one] at heq
    rw [heq] at hpos
    exact (lt_irrefl (0 : WithTop ℤ)) hpos
  have hxord : ord K x = 0 := by
    rw [show x = (x - 1) + 1 by ring, ord_add_eq_min K hneq,
      ord_one, min_eq_right (le_of_lt hpos)]
  let xu : Kˣ := Units.mk0 x hx
  have hxu : xu ∈ unitGroup K := by
    apply (mem_unitGroup_iff_ord_eq_zero K xu).2
    exact hxord
  have hlat : (x - 1) ∈ lattice K ((n + 1 : ℕ) : ℤ) := by
    rw [mem_lattice]
    have hnwZ : ((n + 1 : ℕ) : ℤ) ≤ (w : ℤ) := by exact_mod_cast hnw
    have hnwTop : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ ((w : ℤ) : WithTop ℤ) := by
      exact_mod_cast hnwZ
    exact hnwTop.trans hbound
  refine ⟨⟨xu, hxu⟩, ?_, ?_⟩
  · rfl
  · change xu ∈ unitFiltration K (n + 1)
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice K n xu).2 hlat

/- The cubic different calculation supplies the norm/uniformizer part of the
   strict-range normalization.  This theorem deliberately stops at that
   proved local contribution; it does not identify the correction character
   on arbitrary base-field principal units. -/
theorem cubicNormUniformizerErrorCorrectionCharacter_one
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (eF : ℤ) (heE : 0 < 3 * eF)
    (h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ))
    (d : ℤ)
    (hderiv :
      ord E (aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF)
    (hH : H ≠ 0)
    (hHord : H.order = -(correctionDepth w m : ℤ)) :
    let n := correctionDepth w m
    let x : E := algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3
    ∃ u : unitGroup E,
      ((u : Eˣ) : E) = x ∧
        unitGroupCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H n
          (by dsimp [n, correctionDepth]; omega) hprec hH hHord u = 1 := by
  dsimp
  let n := correctionDepth w m
  have hn : 0 < n := by dsimp [n, correctionDepth]; omega
  have hnw : n + 1 ≤ w := by
    exact (correction_depth_strictly_below_w hlo hhi).2
  obtain ⟨_, d0, _, hd0, _, _, hbound⟩ :=
    cubic_different_norm_depth F E hdegree hres hchar h3ne pi hpi
  have hd_eq : d = d0 := by
    apply WithTop.coe_injective
    exact hderiv.symm.trans hd0
  have hwcast : (w : ℤ) = d0 - 2 := by omega
  let x : E := algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3
  have hboundx : ((w : ℤ) : WithTop ℤ) ≤ ord E (x - 1) := by
    dsimp [x]
    have hwcastTop : ((w : ℤ) : WithTop ℤ) = ((d0 - 2 : ℤ) : WithTop ℤ) := by
      rw [hwcast]
    exact hwcastTop.trans_le hbound
  obtain ⟨u, huval, hufil⟩ :=
    unitGroup_of_order_one_error E w n hn hnw x hboundx
  refine ⟨u, ?_, ?_⟩
  · exact congrArg (fun y : Eˣ => (y : E)) huval
  · exact unitGroupCorrectionCharacter_eq_one_of_mem_unitFiltration
      E (3 * eF) heE h3E pi hpi Psi H n hn hprec hH hHord u hufil

/-- A formal exact-depth witness transports to an actual local unit. -/
theorem unitGroupCorrectionCharacter_exact_depth_of_formal
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (hnontriv : ∃ z : ResidueField K,
      correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1) :
    (∃ u : unitGroup K,
      (u : Kˣ) ∈ unitFiltration K n ∧
        unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
          hprec hH hHord u ≠ 1) ∧
    (∀ u : unitGroup K,
      (u : Kˣ) ∈ unitFiltration K (n + 1) →
        unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
          hprec hH hHord u = 1) := by
  constructor
  · obtain ⟨z, hz⟩ := hnontriv
    let uO := localPrincipalRingUnit K pi hpi n hn z
    let u : unitGroup K :=
      (unitGroupMulEquivRingOfIntegers K).symm uO
    have hEquiv : unitGroupMulEquivRingOfIntegers K u = uO := by
      dsimp [u]
      exact (unitGroupMulEquivRingOfIntegers K).apply_symm_apply uO
    have hz0 :
        (teichmuller K z : K) ∈ lattice K 0 :=
      (mem_lattice_zero_iff K).2 (teichmuller K z).property
    have hpiN :
        (pi : K) ^ n ∈ lattice K (n : ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer K hpi]
      simp
    have hlat :
        ((u : Kˣ) : K) - 1 ∈ lattice K (n : ℤ) := by
      have hmul :
          (teichmuller K z : K) * (pi : K) ^ n ∈
            lattice K (n : ℤ) := by
        simpa using mul_mem_lattice K hz0 hpiN
      rw [show ((u : Kˣ) : K) - 1 =
          ((uO : ringOfIntegers K) : K) - 1 by
            change ((unitGroupMulEquivRingOfIntegers K u : ringOfIntegers K) : K) - 1 = _
            rw [hEquiv]]
      simpa [uO, localPrincipalRingUnit_val] using hmul
    have hu : (u : Kˣ) ∈ unitFiltration K n := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simpa using
        (mem_unitFiltration_succ_iff_sub_mem_lattice K q (u : Kˣ)).2 hlat
    refine ⟨u, hu, ?_⟩
    have hEquiv' :
        (unitGroupMulEquivRingOfIntegers K).toMonoidHom u = uO := hEquiv
    intro hlocal
    rw [unitGroupCorrectionCharacter, MonoidHom.comp_apply, hEquiv',
      ringUnitCorrectionCharacter, MonoidHom.comp_apply,
      ringUnitToTruncatedFormal_principal
        K e he h3 n hn hprec pi hpi z,
      truncatedCorrectionCharacter_principal Psi H n hn hH hHord z] at hlocal
    exact hz hlocal
  · intro u hu
    exact unitGroupCorrectionCharacter_eq_one_of_mem_unitFiltration
      K e he h3 pi hpi Psi H n hn hprec hH hHord u hu

/- The positive order of `3` forces the residue field to have
characteristic three.  This is derived from the local-field hypotheses,
rather than being imposed as a manuscript-level parameter. -/
theorem residueField_charP_three_of_ord_three_pos
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ)) :
    CharP (ResidueField K) 3 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_three).2
  let x : ringOfIntegers K :=
    ⟨(3 : K), (mem_lattice_zero_iff K).1 (by
      rw [mem_lattice, h3]
      exact_mod_cast le_of_lt he)⟩
  have hx : (x : K) ∈ lattice K 1 := by
    change (3 : K) ∈ lattice K 1
    rw [mem_lattice, h3]
    exact_mod_cast he
  have hres : residueMap K x = 0 :=
    (residueMap_eq_zero_iff K x).2 hx
  have hx' : x = (3 : ringOfIntegers K) := by
    apply Subtype.ext
    rfl
  rw [hx'] at hres
  calc
    (3 : ResidueField K) = residueMap K (3 : ringOfIntegers K) :=
      (map_natCast (residueMap K) 3).symm
    _ = 0 := hres

/-- In a local ring, a root of `T^q-T` is determined by its residue when the
residue characteristic divides `q`.  This is the uniqueness input for the
functoriality of the Teichmüller coordinates below. -/
theorem localRing_pow_root_unique
    {R : Type*} [CommRing R] [IsLocalRing R]
    (q : Nat) (hq : (q : IsLocalRing.ResidueField R) = 0)
    (x y : R)
    (hx : x ^ q = x) (hy : y ^ q = y)
    (hxy : IsLocalRing.residue R x = IsLocalRing.residue R y) :
    x = y := by
  let S : R := ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)
  have hSres : IsLocalRing.residue R S = 0 := by
    simp only [S, map_sum, map_mul, map_pow]
    calc
      (∑ x_1 ∈ Finset.range q,
          IsLocalRing.residue R x ^ x_1 * IsLocalRing.residue R y ^ (q - 1 - x_1)) =
          ∑ _ ∈ Finset.range q, (IsLocalRing.residue R y) ^ (q - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hiq : i < q := Finset.mem_range.mp hi
            rw [← hxy]
            rw [← pow_add]
            congr 1
            omega
      _ = 0 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq]
        simp
  have hS : S ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.residue_eq_zero_iff S).mp hSres
  have hunit : IsUnit (1 - S) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits S
      ((IsLocalRing.mem_maximalIdeal S).mp hS)
  have hgeom : S * (x - y) = x ^ q - y ^ q := by
    exact geom_sum₂_mul x y q
  have hfactor : (x - y) * (1 - S) = 0 := by
    calc
      (x - y) * (1 - S) = (x - y) - S * (x - y) := by ring
      _ = (x - y) - (x ^ q - y ^ q) := by rw [hgeom]
      _ = 0 := by rw [hx, hy]; ring
  have hzero : x - y = 0 := by
    exact hunit.mul_right_cancel (by simpa using hfactor)
  exact sub_eq_zero.mp hzero

/-- Teichmüller representatives commute with a residue-degree-one valuative
extension.  The proof is internal: both representatives are roots of the
same cardinality polynomial, and the preceding local-ring uniqueness lemma
identifies them from their common residue. -/
theorem teichmuller_algebraMap_eq_of_residue_char_three
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (z : ResidueField F) :
    algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z) =
      teichmuller E (extensionResidueMap F E z) := by
  letI : Fintype (ResidueField F) := residueFieldFintype F
  letI : Fintype (ResidueField E) := residueFieldFintype E
  let q : Nat := residueCard F
  have hcard : residueCard E = residueCard F :=
    residueCard_eq_of_residueDegree_eq_one F E hres
  have hcard' : Fintype.card (ResidueField E) =
      Fintype.card (ResidueField F) := by
    simpa [residueCard] using hcard
  have hqdiv : 3 ∣ q := by
    obtain ⟨n, _, hn⟩ := FiniteField.card (ResidueField E) 3
    dsimp [q, residueCard]
    rw [← hcard', hn]
    exact dvd_pow (dvd_refl 3) n.ne_zero
  have hqzero : (q : ResidueField E) = 0 := by
    obtain ⟨r, hr⟩ := hqdiv
    rw [hr, Nat.cast_mul, CharP.cast_eq_zero (ResidueField E) 3,
      zero_mul]
  let x : ringOfIntegers E :=
    algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F z)
  let y : ringOfIntegers E := teichmuller E (extensionResidueMap F E z)
  have hresxy : residueMap E x = residueMap E y := by
    dsimp [x, y]
    calc
      residueMap E
          (algebraMap (ringOfIntegers F) (ringOfIntegers E)
            (teichmuller F z)) =
          extensionResidueMap F E (residueMap F (teichmuller F z)) := by
        exact
          (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
            (ValuativeRel.valuation F) (ValuativeRel.valuation E)
            (teichmuller F z)).symm
      _ = extensionResidueMap F E z := by rw [residueMap_teichmuller]
      _ = residueMap E (teichmuller E (extensionResidueMap F E z)) := by
        rw [residueMap_teichmuller]
  have hx : x ^ q = x := by
    dsimp [x, q]
    rw [← map_pow, teichmuller_pow_residueCard F z]
  have hy : y ^ q = y := by
    dsimp [y, q]
    rw [← hcard]
    exact teichmuller_pow_residueCard E (extensionResidueMap F E z)
  exact localRing_pow_root_unique q hqzero x y hx hy hresxy

theorem norm_uniformizer_congruent_at_precision
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (N : ℕ) (hN : 0 < N)
    (hbound : ((N : ℤ) : WithTop ℤ) ≤
      ord E (algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1)) :
    ∃ rho : ringOfIntegers F,
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
        algebraMap (ringOfIntegers F) (ringOfIntegers E) rho - pi ^ 3 ∈
          IsLocalRing.maximalIdeal (ringOfIntegers E) ^ N := by
  have hnorm := ord_norm F E (pi : E)
  rw [hres, one_nsmul, ord_uniformizer E hpi] at hnorm
  let rho : ringOfIntegers F :=
    ⟨Algebra.norm F (pi : E), (mem_lattice_zero_iff F).1 (by
      rw [mem_lattice, hnorm]
      simp)⟩
  have hrhoord : ord F (rho : F) = (1 : WithTop ℤ) := by
    simpa [rho] using hnorm
  have hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F) :=
    (ord_eq_one_iff_isUniformizer F (rho : F)).1 hrhoord
  have hfactor :
      algebraMap F E (Algebra.norm F (pi : E)) - (pi : E) ^ 3 =
        (pi : E) ^ 3 *
          (algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1) := by
    field_simp [hpi.ne_zero]
  have horder : ((N : ℤ) : WithTop ℤ) ≤
      ord E (algebraMap F E (Algebra.norm F (pi : E)) - (pi : E) ^ 3) := by
    rw [hfactor, ord_mul, ord_pow, ord_uniformizer E hpi]
    exact hbound.trans
      (le_add_of_nonneg_left
        (a := ord E (algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1))
        (by norm_num : (0 : WithTop ℤ) ≤ 3))
  refine ⟨rho, hrho, ?_⟩
  apply (mem_maximalIdeal_pow_iff_mem_lattice E N _).2
  rw [mem_lattice]
  have hmap :
      ((algebraMap (ringOfIntegers F) (ringOfIntegers E) rho : ringOfIntegers E) : E) =
        algebraMap F E (Algebra.norm F (pi : E)) := by
    rfl
  change ((N : ℤ) : WithTop ℤ) ≤
    ord E (((algebraMap (ringOfIntegers F) (ringOfIntegers E) rho : ringOfIntegers E) : E) -
      (pi : E) ^ 3)
  rw [hmap]
  exact horder

theorem cubicExtensionUnitGroupCorrectionCharacter_base_restriction
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d : ℤ)
    (hderiv :
      ord E (aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w < m) (hhi : m < 3 * w)
    (hwd : (w : ℤ) = d - 2)
    (Psi : AddChar (ResidueField E) ℂˣ)
    (H : (ResidueField E)⸨X⸩)
    (hH : H ≠ 0)
    (hHord : H.order = -(correctionDepth w m : ℤ))
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ)) :
    ∃ eF : ℤ, ∃ heE : 0 < 3 * eF,
      ∃ h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ),
        ∃ hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF,
        ∀ uF : (ringOfIntegers F)ˣ,
          unitGroupCorrectionCharacter E (3 * eF) heE h3E pi hpi Psi H
            (correctionDepth w m) (by dsimp [correctionDepth]; omega)
            hprec
            hH hHord
            ((unitGroupMulEquivRingOfIntegers E).symm
              (Units.map (algebraMap (ringOfIntegers F) (ringOfIntegers E)).toMonoidHom uF)) = 1 := by
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  obtain ⟨eF, d0, h3F, hd0, _, hbound, hnormbound⟩ :=
    cubic_different_norm_depth F E hdegree hres hchar h3ne pi hpi
  have hd_eq : d = d0 := by
    apply WithTop.coe_injective
    exact hderiv.symm.trans hd0
  have hw_bound : (w : ℤ) ≤ 3 * eF := by
    rw [hwd, hd_eq]
    exact hbound
  have heF : 0 < eF := by
    have h3top : ord F (3 : F) ≠ ⊤ := (ord_ne_top_iff F).2 h3ne
    rw [h3F] at h3top
    omega
  have heE : 0 < 3 * eF := by omega
  have h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ) :=
    GL3LLC.CorrectionFieldJets.ord_three_in_cubic_totally_ramified
      F E eF h3F hram
  have hprecZ := correction_character_precision_int
    (e := eF) (w := (w : ℤ)) (m := (m : ℤ)) (by omega) (by omega)
    hw_bound hm
  have hnw : correctionDepth w m + 1 ≤ w :=
    (correction_depth_strictly_below_w hlo hhi).2
  let n := correctionDepth w m
  let N := n + 1
  let L := (N + 2) / 3
  have hn : 0 < n := by dsimp [n, correctionDepth]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hNn : N = n + 1 := by rfl
  have hNw : N ≤ w := by simpa [N, n] using hnw
  have hNle : ((N : ℤ) : WithTop ℤ) ≤ (w : ℤ) := by exact_mod_cast hNw
  have hdepthcast : ((correctionDepth w m : ℕ) : ℤ) =
      3 * (w : ℤ) - (m : ℤ) := by
    change ((3 * w - m : ℕ) : ℤ) =
      3 * (w : ℤ) - (m : ℤ)
    rw [Nat.cast_sub (Nat.le_of_lt hhi)]
    norm_num [Nat.cast_mul]
  have hprecInt : (correctionDepth w m : ℤ) + 1 ≤ 3 * eF := by
    rw [hdepthcast]
    exact hprecZ.2.2.2
  have hNE : (N : ℤ) ≤ 3 * eF := by
    simpa [N, n, Nat.cast_add, Nat.cast_one] using hprecInt
  have hL : 0 < L := by
    dsimp [L, N, n]
    omega
  have hLe : (L : ℤ) ≤ eF := by
    have heFcast : (Int.toNat eF : ℤ) = eF := by
      exact Int.toNat_of_nonneg (le_of_lt heF)
    have hprecNat : correctionDepth w m + 1 ≤ 3 * Int.toNat eF := by
      have hprecInt' : (correctionDepth w m : ℤ) + 1 ≤
          (3 * Int.toNat eF : ℕ) := by
        rw [show ((3 * Int.toNat eF : ℕ) : ℤ) = 3 * eF by
          simp [heFcast]]
        exact hprecInt
      exact_mod_cast hprecInt'
    have hLnat : L ≤ Int.toNat eF := by
      dsimp [L, N, n]
      omega
    rw [← heFcast]
    exact_mod_cast hLnat
  have h3L : N ≤ 3 * L := by
    dsimp [L]
    omega
  have hLi : ∀ i < L, 3 * i < N := by
    intro i hi
    change i < (N + 2) / 3 at hi
    have hdiv : 3 * ((N + 2) / 3) ≤ N + 2 := Nat.mul_div_le _ _
    omega
  have hboundN : ((N : ℤ) : WithTop ℤ) ≤
      ord E (algebraMap F E (Algebra.norm F (pi : E)) / (pi : E) ^ 3 - 1) :=
    hNle.trans (by
      rw [show (w : ℤ) = d0 - 2 by omega]
      exact_mod_cast hnormbound)
  obtain ⟨rho, hrho, hrhoE⟩ := norm_uniformizer_congruent_at_precision
    F E hres pi hpi N hN hboundN
  have hprecN : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF := by
    rw [Nat.cast_add, Nat.cast_one, hdepthcast]
    exact hprecZ.2.2.2
  have hprecN' : ((n + 1 : ℕ) : ℤ) ≤ 3 * eF := by
    simpa [hNn] using hNE
  letI : CharP (ResidueField E) 3 :=
    residueField_charP_three_of_ord_three_pos E (3 * eF) heE h3E
  have hteich := fun z : ResidueField F =>
    teichmuller_algebraMap_eq_of_residue_char_three F E hres (by infer_instance) z
  refine ⟨eF, heE, h3E, hprecN, ?_⟩
  intro uF
  obtain ⟨p, hp, hbase⟩ := exists_ringPolynomial_congruent_to_unit
    F eF heF h3F L hL hLe rho hrho uF
  have hp0 := ringPolynomial_coeff_zero_ne_zero_of_unit_congruent
    F eF heF h3F L hL hLe rho hrho uF p hbase
  have hring := unitGroupCorrectionCharacter_eq_one_of_base_polynomial
    F E eF (3 * eF) heF heE h3F h3E hram N L hN hNE hL hLe h3L hLi
    rho hrho pi hpi hteich hrhoE Psi H n hn hNn hprecN' hH hHord uF p hp hp0 hbase
  simpa [unitGroupCorrectionCharacter] using hring

/- The manuscript exact-depth witness, transported all the way to the actual
local unit group. -/
theorem manuscriptUnitGroupCorrectionCharacter_exact_depth
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ) (hPsi : Psi ≠ 1)
    (w m : ℕ) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField K)
    (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField K)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ e) :
    letI : CharP (ResidueField K) 3 :=
      residueField_charP_three_of_ord_three_pos K e he h3
    let n := correctionDepth w m
    let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
    let hn : 0 < n := by
      dsimp [n, correctionDepth]
      omega
    let hHord : H.order = -(n : ℤ) := by
      obtain ⟨hord, _⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by
            omega)
      dsimp [H, n, correctionDepth]
      rw [hord]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    let hH : H ≠ 0 := by
      obtain ⟨_, hlead⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by
            omega)
      intro hzero
      have hc := congrArg HahnSeries.leadingCoeff hzero
      rw [hlead] at hc
      have hmcast : (m : ResidueField K) ≠ 0 := by
        intro hm0
        apply hm
        exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
          (by simpa using hm0)
      have hleadne :
          (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
          (inv_ne_zero (pow_ne_zero 3 hD0))
      exact hleadne (by simpa using hc)
    ((∃ u : unitGroup K,
        (u : Kˣ) ∈ unitFiltration K n ∧
          unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
            hprec hH hHord u ≠ 1) ∧
      (∀ u : unitGroup K,
        (u : Kˣ) ∈ unitFiltration K (n + 1) →
          unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
            hprec hH hHord u = 1)) := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos K e he h3
  dsimp
  let n := correctionDepth w m
  let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
  have hn : 0 < n := by
    dsimp [n, correctionDepth]
    omega
  obtain ⟨hHord0, hHlead⟩ :=
    manuscriptCorrectionH_order_and_leadingCoeff
      (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
  have hHord : H.order = -(n : ℤ) := by
    dsimp [H, n, correctionDepth]
    rw [hHord0]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hH : H ≠ 0 := by
    intro hzero
    have hc := congrArg HahnSeries.leadingCoeff hzero
    rw [hHlead] at hc
    have hmcast : (m : ResidueField K) ≠ 0 := by
      intro hm0
      apply hm
      exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
        (by simpa using hm0)
    have hleadne :
        (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
        (inv_ne_zero (pow_ne_zero 3 hD0))
    exact hleadne (by simpa using hc)
  have hcast : ((n : ℕ) : ℤ) = 3 * (w : ℤ) - (m : ℤ) := by
    dsimp [n, correctionDepth]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hformal :=
    manuscriptCorrectionValue_exact_depth
      Psi hPsi (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by
        omega)
  have hnontriv : ∃ z : ResidueField K,
      correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1 := by
    dsimp [H, n]
    rw [hcast]
    exact hformal.1
  exact
    unitGroupCorrectionCharacter_exact_depth_of_formal
      K e he h3 pi hpi Psi H n hn hprec hH hHord hnontriv

/-- The finite-precision hypothesis in the concrete theorem follows from the
actual cubic different calculation.  The hypothesis `hwd` identifies the
manuscript integer `w` with the different exponent minus two; no precision or
residue-characteristic assumption is hidden in this bridge. -/
theorem cubicExtensionManuscriptUnitGroupCorrectionCharacter_exact_depth
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (h3ne : (3 : F) ≠ 0)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (d : ℤ)
    (hderiv :
      ord E (aeval (pi : E) (Polynomial.derivative (minpoly F (pi : E)))) =
        (d : WithTop ℤ))
    (w m : ℕ) (hlo : 2 * w ≤ m) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField E)
    (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField E)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (Psi : AddChar (ResidueField E) ℂˣ) (hPsi : Psi ≠ 1)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hwd : (w : ℤ) = d - 2) :
    ∃ eF : ℤ, ∃ heE : 0 < 3 * eF,
      ∃ h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ),
        ∃ hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF,
          ord F (3 : F) = (eF : WithTop ℤ) ∧
            (letI : CharP (ResidueField E) 3 :=
              residueField_charP_three_of_ord_three_pos E (3 * eF)
                (by omega) h3E
             let n := correctionDepth w m
             let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
             let hn : 0 < n := by
               dsimp [n, correctionDepth]
               omega
             let hHord : H.order = -(n : ℤ) := by
               obtain ⟨hord, _⟩ :=
                 manuscriptCorrectionH_order_and_leadingCoeff
                   (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by
                     omega)
               dsimp [H, n, correctionDepth]
               rw [hord]
               rw [Nat.cast_sub (by omega)]
               push_cast
               ring
             let hH : H ≠ 0 := by
               obtain ⟨_, hlead⟩ :=
                 manuscriptCorrectionH_order_and_leadingCoeff
                   (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by
                     omega)
               intro hzero
               have hc := congrArg HahnSeries.leadingCoeff hzero
               rw [hlead] at hc
               have hmcast : (m : ResidueField E) ≠ 0 := by
                 intro hm0
                 apply hm
                 exact (CharP.intCast_eq_zero_iff (ResidueField E) 3
                   (m : ℤ)).mp (by simpa using hm0)
               have hleadne :
                   (m : ResidueField E) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
                 mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
                   (inv_ne_zero (pow_ne_zero 3 hD0))
               exact hleadne (by simpa using hc)
             ((∃ u : unitGroup E,
                 (u : Eˣ) ∈ unitFiltration E n ∧
                   unitGroupCorrectionCharacter E (3 * eF) heE h3E pi hpi
                     Psi H n hn hprec hH hHord u ≠ 1) ∧
               (∀ u : unitGroup E,
                 (u : Eˣ) ∈ unitFiltration E (n + 1) →
                   unitGroupCorrectionCharacter E (3 * eF) heE h3E pi hpi
                     Psi H n hn hprec hH hHord u = 1)))
  := by
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  obtain ⟨eF, d0, h3F, hd0, _, hbound, _⟩ :=
    cubic_different_norm_depth F E hdegree hres hchar h3ne pi hpi
  have hd_eq : d = d0 := by
    apply WithTop.coe_injective
    exact hderiv.symm.trans hd0
  have hw_bound : (w : ℤ) ≤ 3 * eF := by
    rw [hwd, hd_eq]
    exact hbound
  have hw_pos : 0 < (w : ℤ) := by
    have : 0 < w := by omega
    exact_mod_cast this
  have heE : 0 < 3 * eF := by omega
  have h3E : ord E (3 : E) = ((3 * eF : ℤ) : WithTop ℤ) :=
    GL3LLC.CorrectionFieldJets.ord_three_in_cubic_totally_ramified
      F E eF h3F hram
  have hloZ : 2 * (w : ℤ) ≤ (m : ℤ) := by
    exact_mod_cast hlo
  have hhiZ : (m : ℤ) < 3 * (w : ℤ) := by
    exact_mod_cast hhi
  have hprecZ := correction_character_precision_int
    (e := eF) (w := (w : ℤ)) (m := (m : ℤ))
    hloZ hhiZ hw_bound hm
  have hnsub : m ≤ 3 * w := by omega
  have hcast :
      ((correctionDepth w m : ℕ) : ℤ) =
        3 * (w : ℤ) - (m : ℤ) := by
    dsimp [correctionDepth]
    rw [Nat.cast_sub hnsub]
    push_cast
    ring
  have hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ 3 * eF := by
    rw [Nat.cast_add, Nat.cast_one, hcast]
    exact hprecZ.2.2.2
  refine ⟨eF, heE, h3E, hprec, h3F, ?_⟩
  exact manuscriptUnitGroupCorrectionCharacter_exact_depth
    E (3 * eF) heE h3E pi hpi Psi hPsi w m hhi R a D0 ha hD0 Wc Dc
      hW0 hDc0 hm hprec

/- The concrete leading-unit formula after transporting the formal
   correction character to actual local units. -/
theorem manuscriptUnitGroupCorrectionCharacter_principal_value
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (w m : ℕ) (hhi : m < 3 * w)
    (R : Nat) (a D0 : ResidueField K)
    (ha : a ≠ 0) (hD0 : D0 ≠ 0)
    (Wc Dc : Fin (R + 1) → ResidueField K)
    (hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0)
    (hm : ¬ (3 : ℤ) ∣ (m : ℤ))
    (hprec : ((correctionDepth w m + 1 : ℕ) : ℤ) ≤ e)
    (z : ResidueField K) :
    letI : CharP (ResidueField K) 3 :=
      residueField_charP_three_of_ord_three_pos K e he h3
    let n := correctionDepth w m
    let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
    let hn : 0 < n := by
      dsimp [n, correctionDepth]
      omega
    let hHord : H.order = -(n : ℤ) := by
      obtain ⟨hord, _⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      dsimp [H, n, correctionDepth]
      rw [hord]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    let hH : H ≠ 0 := by
      obtain ⟨_, hlead⟩ :=
        manuscriptCorrectionH_order_and_leadingCoeff
          (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
      intro hzero
      have hc := congrArg HahnSeries.leadingCoeff hzero
      rw [hlead] at hc
      have hmcast : (m : ResidueField K) ≠ 0 := by
        intro hm0
        apply hm
        exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
          (by simpa using hm0)
      have hleadne :
          (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
          (inv_ne_zero (pow_ne_zero 3 hD0))
      exact hleadne (by simpa using hc)
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord
      ((unitGroupMulEquivRingOfIntegers K).symm
        (localPrincipalRingUnit K pi hpi n hn z)) =
      Psi (z / (a * D0 ^ 3)) := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos K e he h3
  dsimp
  let n := correctionDepth w m
  let H := manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc
  have hn : 0 < n := by
    dsimp [n, correctionDepth]
    omega
  obtain ⟨hHord0, hHlead⟩ :=
    manuscriptCorrectionH_order_and_leadingCoeff
      (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega)
  have hHord : H.order = -(n : ℤ) := by
    dsimp [H, n, correctionDepth]
    rw [hHord0]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hH : H ≠ 0 := by
    intro hzero
    have hc := congrArg HahnSeries.leadingCoeff hzero
    rw [hHlead] at hc
    have hmcast : (m : ResidueField K) ≠ 0 := by
      intro hm0
      apply hm
      exact (CharP.intCast_eq_zero_iff (ResidueField K) 3 (m : ℤ)).mp
        (by simpa using hm0)
    have hleadne :
        (m : ResidueField K) * a⁻¹ * (D0 ^ 3)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmcast (inv_ne_zero ha))
        (inv_ne_zero (pow_ne_zero 3 hD0))
    exact hleadne (by simpa using hc)
  have hcast : ((n : ℕ) : ℤ) = 3 * (w : ℤ) - (m : ℤ) := by
    dsimp [n, correctionDepth]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hvalue := unitGroupCorrectionCharacter_principal_value
    K e he h3 pi hpi Psi H n hn hprec hH hHord z
  rw [hvalue]
  rw [correctionValue]
  change Psi (correctionExponent
    (manuscriptCorrectionH (m : ℤ) (w : ℤ) R a Wc Dc)
      (principalUnit (n : ℤ) z)) = Psi (z / (a * D0 ^ 3))
  rw [hcast,
    manuscriptCorrectionExponent_leadingUnit
      (m : ℤ) (w : ℤ) R hm a D0 ha hD0 Wc Dc hW0 hDc0 (by omega) z]

/-! The local unit character extends to all of `Kˣ` by removing the unique
uniformizer power.  This is the field-level extension step in the manuscript
construction; the valuation-zero proof is included here rather than hidden in
an additional assumption. -/

noncomputable def unitGroupOrderOfUnit
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (u : Kˣ) : ℤ :=
  Classical.choose (WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff K).2 (Units.ne_zero u)))

theorem unitGroupOrderOfUnit_spec
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (u : Kˣ) :
    ord K (u : K) = (unitGroupOrderOfUnit K u : WithTop ℤ) := by
  exact (Classical.choose_spec (WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff K).2 (Units.ne_zero u)))).symm

theorem unitGroupOrderOfUnit_mul
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (u v : Kˣ) :
    unitGroupOrderOfUnit K (u * v) =
      unitGroupOrderOfUnit K u + unitGroupOrderOfUnit K v := by
  apply WithTop.coe_eq_coe.mp
  change ((unitGroupOrderOfUnit K (u * v) : ℤ) : WithTop ℤ) = _
  rw [← unitGroupOrderOfUnit_spec K (u * v)]
  change ord K ((u : K) * (v : K)) = _
  rw [ord_mul,
    unitGroupOrderOfUnit_spec K u, unitGroupOrderOfUnit_spec K v,
    WithTop.coe_add]

noncomputable def unitGroupUniformizerUnit
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) : Kˣ :=
  Units.mk0 (pi : K)
    ((ord_ne_top_iff K).1 (by simp [ord_uniformizer K hpi]))

noncomputable def unitGroupUnitPart
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    Kˣ → unitGroup K := fun u =>
  ⟨u * (unitGroupUniformizerUnit K pi hpi) ^
      (-(unitGroupOrderOfUnit K u)), by
    apply (mem_unitGroup_iff_ord_eq_zero K _).2
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [ord_mul, ord_zpow, unitGroupOrderOfUnit_spec]
    have hpiunit :
        ord K ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) =
          (1 : WithTop ℤ) := by
      change ord K (pi : K) = (1 : WithTop ℤ)
      exact ord_uniformizer K hpi
    rw [hpiunit]
    have hz : (unitGroupOrderOfUnit K u) • (1 : WithTop ℤ) =
        (unitGroupOrderOfUnit K u : WithTop ℤ) := by
      cases unitGroupOrderOfUnit K u with
      | ofNat n =>
          rw [Int.ofNat_eq_natCast, natCast_zsmul]
          convert (WithTop.coe_nsmul (1 : ℤ) n).symm using 1 <;> simp
      | negSucc n =>
          rw [negSucc_zsmul]
          simpa [Int.negSucc_eq, WithTop.coe_nsmul, WithTop.coe_one] using
            congrArg Neg.neg (WithTop.coe_nsmul (1 : ℤ) (n + 1)).symm
    rw [← hz]
    simp only [neg_zsmul,
      LinearOrderedAddCommGroupWithTop.add_neg_cancel_iff_ne_top]
    simpa [hz] using
      (WithTop.coe_ne_top :
        (unitGroupOrderOfUnit K u : WithTop ℤ) ≠ ⊤)⟩

noncomputable def unitGroupUnitPartHom
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    Kˣ →* unitGroup K where
  toFun := unitGroupUnitPart K pi hpi
  map_one' := by
    have hzero : unitGroupOrderOfUnit K (1 : Kˣ) = 0 := by
      apply WithTop.coe_eq_coe.mp
      simpa using (unitGroupOrderOfUnit_spec K (1 : Kˣ)).symm
    apply Subtype.ext
    apply Units.ext
    simp [unitGroupUnitPart, hzero]
  map_mul' := by
    intro u v
    have hmul := unitGroupOrderOfUnit_mul K u v
    apply Subtype.ext
    apply Units.ext
    dsimp [unitGroupUnitPart]
    rw [hmul]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change ((u : K) * (v : K) *
        ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ^
          (-(unitGroupOrderOfUnit K u + unitGroupOrderOfUnit K v))) =
      ((u : K) * ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ^
          (-(unitGroupOrderOfUnit K u))) *
        ((v : K) * ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ^
          (-(unitGroupOrderOfUnit K v)))
    have hunit0 :
        ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ≠ 0 :=
      Units.ne_zero _
    rw [neg_add, zpow_add₀ hunit0]
    ring

noncomputable def correctionCharacterOnUnits
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    Kˣ →* ℂˣ :=
  (unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
    hprec hH hHord).comp
  (unitGroupUnitPartHom K pi hpi)

theorem unitGroupUnitPart_of_mem_unitGroup
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (u : Kˣ) (hu : u ∈ unitGroup K) :
    unitGroupUnitPart K pi hpi u = ⟨u, hu⟩ := by
  have hzero : unitGroupOrderOfUnit K u = 0 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec K u]
    exact (mem_unitGroup_iff_ord_eq_zero K u).1 hu
  apply Subtype.ext
  apply Units.ext
  simp [unitGroupUnitPart, hzero]

theorem correctionCharacterOnUnits_of_mem_unitGroup
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : unitGroup K) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord (u : Kˣ) =
      unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
        hprec hH hHord u := by
  rw [correctionCharacterOnUnits, MonoidHom.comp_apply]
  change
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord (unitGroupUnitPart K pi hpi (u : Kˣ)) = _
  rw [unitGroupUnitPart_of_mem_unitGroup K pi hpi (u : Kˣ) u.property]

theorem correctionCharacterOnUnits_uniformizer
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord (unitGroupUniformizerUnit K pi hpi) = 1 := by
  rw [correctionCharacterOnUnits, MonoidHom.comp_apply]
  have horder :
      unitGroupOrderOfUnit K (unitGroupUniformizerUnit K pi hpi) = 1 := by
    apply WithTop.coe_eq_coe.mp
    rw [← unitGroupOrderOfUnit_spec K (unitGroupUniformizerUnit K pi hpi)]
    change ord K (pi : K) = (1 : WithTop ℤ)
    exact ord_uniformizer K hpi
  have hpart :
      unitGroupUnitPart K pi hpi (unitGroupUniformizerUnit K pi hpi) = 1 := by
    apply Subtype.ext
    apply Units.ext
    simp [unitGroupUnitPart, horder]
  rw [show unitGroupUnitPartHom K pi hpi
      (unitGroupUniformizerUnit K pi hpi) =
      unitGroupUnitPart K pi hpi (unitGroupUniformizerUnit K pi hpi) by rfl,
    hpart]
  exact map_one _

/-! The preceding extension is normalized by an explicit decomposition: every
unit is its valuation-zero part times the selected uniformizer power. -/

theorem unitGroupUnitPart_decomposition
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (u : Kˣ) :
    ((unitGroupUnitPart K pi hpi u : unitGroup K) : Kˣ) *
        (unitGroupUniformizerUnit K pi hpi) ^
          (unitGroupOrderOfUnit K u) = u := by
  apply Units.ext
  simp only [unitGroupUnitPart, Units.val_mul, Units.val_zpow_eq_zpow_val]
  change ((u : K) *
      ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ^
        (-(unitGroupOrderOfUnit K u))) *
      ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ^
        (unitGroupOrderOfUnit K u) = (u : K)
  have hunit0 :
      ((unitGroupUniformizerUnit K pi hpi : Kˣ) : K) ≠ 0 :=
    Units.ne_zero _
  rw [mul_assoc, ← zpow_add₀ hunit0, neg_add_cancel, zpow_zero, mul_one]

theorem correctionCharacterOnUnits_eq_unitPart
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : Kˣ) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord u =
      unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
        hprec hH hHord (unitGroupUnitPart K pi hpi u) := by
  rfl

theorem correctionCharacterOnUnits_decomposition
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : Kˣ) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord u =
      correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
        hprec hH hHord
        ((unitGroupUnitPart K pi hpi u : unitGroup K) : Kˣ) := by
  have hdecomp := unitGroupUnitPart_decomposition K pi hpi u
  have hchar := congrArg
    (correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord) hdecomp
  rw [map_mul, map_zpow,
    correctionCharacterOnUnits_uniformizer K e he h3 pi hpi Psi H n hn
      hprec hH hHord,
    one_zpow, mul_one] at hchar
  exact hchar.symm

/-! A nonzero Teichmuller lift is a valuation-zero unit.  In residue
characteristic three every residue element is a cube, so the correction
character is trivial on these normalized residue representatives. -/

noncomputable def teichmullerUnit
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (z : ResidueField K) (hz : z ≠ 0) : Kˣ :=
  Units.mk0 (teichmuller K z : K) (by
    intro h
    have hsub : teichmuller K z = (0 : ringOfIntegers K) := by
      apply Subtype.ext
      exact h
    have hres : residueMap K (teichmuller K z) = 0 := by
      rw [hsub]
      simp
    rw [residueMap_teichmuller] at hres
    exact hz hres)

theorem teichmullerUnit_mem_unitGroup
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (z : ResidueField K) (hz : z ≠ 0) :
    teichmullerUnit K z hz ∈ unitGroup K := by
  apply (mem_unitGroup_iff_ord_eq_zero K _).2
  have htop : ord K (teichmullerUnit K z hz : K) ≠ ⊤ :=
    (ord_ne_top_iff K).2 (Units.ne_zero _)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp htop
  have h0 : (teichmullerUnit K z hz : K) ∈ lattice K 0 := by
    change (teichmuller K z : K) ∈ lattice K 0
    exact (mem_lattice_zero_iff K).2 (teichmuller K z).property
  rw [mem_lattice, ← hq] at h0
  have hq0 : 0 ≤ q := by exact_mod_cast h0
  have hqnot : ¬ (1 : ℤ) ≤ q := by
    intro hq1
    apply (show ¬ (teichmuller K z : K) ∈ lattice K 1 from by
      intro hmem
      have hres := (residueMap_eq_zero_iff K (teichmuller K z)).2 hmem
      rw [residueMap_teichmuller] at hres
      exact hz hres)
    rw [mem_lattice]
    change (1 : WithTop ℤ) ≤ ord K (teichmullerUnit K z hz : K)
    rw [← hq]
    exact_mod_cast hq1
  have hqzero : q = 0 := by omega
  rw [show ord K (teichmullerUnit K z hz : K) = (q : WithTop ℤ) from hq.symm]
  simp [hqzero]

theorem residueField_cube_surjective_of_ord_three_pos
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ)) :
    Function.Surjective (fun z : ResidueField K => z ^ 3) := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos K e he h3
  apply Finite.surjective_of_injective
  intro x y hxy
  change x ^ 3 = y ^ 3 at hxy
  have hthree : (3 : ResidueField K) = 0 := CharP.cast_eq_zero _ 3
  have hzero : (x - y) ^ 3 = 0 := by
    calc
      (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
        ring_nf
        simp [hthree]
      _ = 0 := by rw [hxy]; simp
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)

noncomputable def teichmullerUnitGroup
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (z : ResidueField K) (hz : z ≠ 0) : unitGroup K :=
  ⟨teichmullerUnit K z hz, teichmullerUnit_mem_unitGroup K z hz⟩

theorem unitGroupCorrectionCharacter_teichmuller_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : ResidueField K) (hz : z ≠ 0) :
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord (teichmullerUnitGroup K z hz) = 1 := by
  letI : CharP (ResidueField K) 3 :=
    residueField_charP_three_of_ord_three_pos K e he h3
  obtain ⟨r, hr⟩ := residueField_cube_surjective_of_ord_three_pos K e he h3 z
  change r ^ 3 = z at hr
  have hrne : r ≠ 0 := by
    intro hr0
    apply hz
    rw [← hr, hr0]
    simp
  have hcube : teichmullerUnitGroup K z hz =
      (teichmullerUnitGroup K r hrne) ^ 3 := by
    apply Subtype.ext
    apply Units.ext
    change (teichmullerUnit K z hz : K) =
      (teichmullerUnit K r hrne : K) ^ 3
    simp only [teichmullerUnit, Units.val_mk0]
    have hmap := map_pow (teichmuller K) r 3
    have hmapK := congrArg (fun t : ringOfIntegers K => (t : K)) hmap
    rw [hr] at hmapK
    exact hmapK
  rw [hcube]
  exact unitGroupCorrectionCharacter_cube_one K e he h3 pi hpi Psi H n hn
    hprec hH hHord (teichmullerUnitGroup K r hrne)

set_option maxHeartbeats 800000 in
theorem correctionCharacterOnUnits_teichmuller_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : ResidueField K) (hz : z ≠ 0) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord (teichmullerUnit K z hz) = 1 := by
  have hmem := correctionCharacterOnUnits_of_mem_unitGroup K e he h3 pi hpi Psi H n hn
    hprec hH hHord (teichmullerUnitGroup K z hz)
  have hmem' : correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord (teichmullerUnit K z hz) =
    unitGroupCorrectionCharacter K e he h3 pi hpi Psi H n hn
      hprec hH hHord (teichmullerUnitGroup K z hz) := by
    simpa [teichmullerUnitGroup] using hmem
  rw [hmem']
  exact unitGroupCorrectionCharacter_teichmuller_one K e he h3 pi hpi Psi H n hn
    hprec hH hHord z hz

theorem correctionCharacterOnUnits_normalized_parameter_one
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (Psi : AddChar (ResidueField K) ℂˣ)
    (H : (ResidueField K)⸨X⸩)
    (n : ℕ) (hn : 0 < n)
    (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : ResidueField K) (hz : z ≠ 0) (m : ℤ) :
    correctionCharacterOnUnits K e he h3 pi hpi Psi H n hn
      hprec hH hHord
      (teichmullerUnit K z hz * (unitGroupUniformizerUnit K pi hpi) ^ (-m)) = 1 := by
  rw [map_mul, map_zpow,
    correctionCharacterOnUnits_teichmuller_one K e he h3 pi hpi Psi H n hn
      hprec hH hHord z hz,
    correctionCharacterOnUnits_uniformizer K e he h3 pi hpi Psi H n hn
      hprec hH hHord,
    one_zpow, one_mul]

end GL3LLC.LocalCorrectionCharacter
