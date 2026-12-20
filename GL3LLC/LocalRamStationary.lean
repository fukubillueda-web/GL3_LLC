import GL3LLC.AutomorphicScalarLinear
import GL3LLC.TameHighNorm
import GL3LLC.Section17LoweringUnitLayer

/-!
# Rank-one inputs for the totally ramified tame calculation

The ordinary stationary numerator gives a linearizer in every residue
characteristic. At even Swan depth the remaining factor is a sum over
the residue field, with no division by two in the field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open LocalWeil CubicInductionConstant EpsilonPower

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A half-depth coefficient, including the tame convention. -/
theorem coefficient_exists (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ν : LocalQuasiCharData F) : ∃ c, TwistCoefficient F ψ ν c := by
  let d := ν.conductor - 1
  by_cases hd : d = 0
  · refine ⟨0, Or.inl ⟨hd,rfl⟩, ?_⟩
    intro u hu
    have ht := (ν.trivialOnUnitFiltration_iff (d/2+1)).mpr (by unfold d at *; omega) u hu
    simpa using ht
  have hr : IsLamprechtStationaryDepth ν.conductor (d/2+1) := by
    unfold d at *
    exact ⟨by omega, by omega, by omega⟩
  have hΓ : ord F (1 : F) = ((1 + ψ.conductor : ℤ) : WithTop ℤ) := by simp [hψ]
  obtain ⟨c, hc⟩ := latticeQuotientMk_surjective F (sub_le_sub_left hr.int_le_conductor 1)
    (stationaryNumeratorClass F ν ψ 1 hr 1 hΓ)
  have hv := stationaryNumeratorClass_representative_ord F ν ψ 1 hr 1 hΓ c hc
  refine ⟨(c:F), Or.inr ⟨Nat.pos_of_ne_zero hd, ?_⟩, ?_⟩
  · have e : (1:ℤ) - (ν.conductor:ℤ) = -((d : ℕ) : ℤ) := by
      unfold d at *
      omega
    rw [hv,e]
    simp [d]
  intro u hu
  let x : lattice F ((d/2+1 : ℕ) : ℤ) := ⟨(u:F)-1, unit_displacement_mem F hr.pos hu⟩
  have he : (positiveUnitOfLattice F hr.pos x : Fˣ) = u := by
    apply Units.ext
    rw [coe_positiveUnitOfLattice]
    exact add_sub_cancel 1 (u:F)
  have h := stationaryNumeratorClass_linearization F ν ψ 1 hr 1 hΓ c hc x
  rw [he, Units.val_one, div_one] at h
  exact h

/-- A linearizer with exact valuation determines the exact conductor. -/
theorem conductor (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (χ : ContinuousQuasiChar F) (n : ℕ) (hn : 0 < n) (c : F)
    (hco : ord F c = ((-(n : ℤ)) : WithTop ℤ))
    (hμ : ∀ u ∈ unitFiltration F (n/2+1), χ u = ψ.character (c * ((u:F)-1))) :
    IsMultiplicativeConductor F χ (n+1) := by
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    rw [hμ u (unitFiltration_antitone F (by omega) hu)]
    have hx := unit_displacement_mem F (by omega : 0 < n+1) hu
    have hcm : c ∈ lattice F (-((n : ℕ) : ℤ)) := (mem_lattice F).mpr hco.ge
    exact (ψ.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice F hcm hx)
  intro hvan
  obtain ⟨y, hy, hy'⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
  have hx : y / c ∈ lattice F ((n : ℕ) : ℤ) := by
    rw [div_mem_lattice_iff F _ _ (-((n : ℕ) : ℤ)) _ hco, neg_add_cancel]
    exact hy
  let u := positiveUnitOfLattice F hn ⟨_, hx⟩
  have hv := hvan u.val u.property
  rw [hμ u.val (unitFiltration_antitone F (by omega) u.property)] at hv
  have hc0 : c ≠ 0 := (ord_ne_top_iff F).mp (by rw [hco]; exact WithTop.coe_ne_top)
  change ψ.character (c * ((u.val : F) - 1)) = 1 at hv
  rw [show (u.val : F) = 1 + y / c from coe_positiveUnitOfLattice F _ _,
    add_sub_cancel_left, mul_div_cancel₀ _ hc0] at hv
  exact hy' hv

/-- A definite set of middle principal units. -/
def digitUnit (rho : ringOfIntegers F) (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (a : ℕ) (ha : 0 < a) (z : ResidueField F) : Fˣ :=
  (positiveUnitOfLattice F ha ⟨(rho : F)^a * (teichmuller F z:F), by
    have h : (rho : F)^a ∈ lattice F (a:ℤ) := by
      rw [mem_lattice, ord_pow, ord_uniformizer F hrho]
      simp
    simpa using mul_mem_lattice F h ((mem_lattice_zero_iff F).mpr (teichmuller F z).property)⟩).val

theorem digitUnit_val (rho : ringOfIntegers F) (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (a : ℕ) (ha : 0 < a) (z : ResidueField F) :
    (digitUnit F rho hrho a ha z : F) = 1 + (rho : F)^a * (teichmuller F z:F) := rfl

theorem digitUnit_mem (rho : ringOfIntegers F) (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (a : ℕ) (ha : 0 < a) (z : ResidueField F) :
    digitUnit F rho hrho a ha z ∈ unitFiltration F a := by
  unfold digitUnit
  exact Subtype.property _

def term (ψ : LocalAddCharData F) (χ : ContinuousQuasiChar F) (x y : Fˣ) : ℂ :=
  (χ (x*y) : ℂ)⁻¹ * (ψ.character ((x:F)*(y:F)):ℂ)

theorem term_split (ψ : LocalAddCharData F) (χ : ContinuousQuasiChar F) (x y : Fˣ) :
    term F ψ χ x y = term F ψ χ x 1 *
      ((ψ.character ((x:F) * ((y:F)-1)):ℂ) * (χ y : ℂ)⁻¹) := by
  unfold term
  rw [Units.val_one, mul_one, mul_one, map_mul, Units.val_mul,
    show (x:F)*(y:F) = (x:F) + (x:F)*((y:F)-1) by ring,
    ContinuousAddChar.map_add_eq_mul, Units.val_mul, mul_inv]
  ring

theorem stationary_odd (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (n : ℕ) (hd : nu.conductor = n+1) (ho : Odd n)
    (c : Fˣ) (hc : ord F (c:F) = ((-(n:ℤ)):WithTop ℤ))
    (hlin : ∀ u ∈ unitFiltration F (n/2+1), nu.character u = psi.character ((c:F)*((u:F)-1)))
    (Gamma : AdmissibleGamma F nu psi) :
    deltaFinite nu psi Gamma = term F psi nu.character c 1 := by
  obtain ⟨r,hr⟩ := ho
  have hval : ord F (c:F) = ((-((nu.conductor : ℤ) + psi.conductor)) : WithTop ℤ) := by
    rw [hc,hpsi]
    norm_cast
    omega
  rw [show n/2+1 = r+1 by omega] at hlin
  rw [StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even F nu psi (r+1) (by omega)
    (by omega) c hval hlin Gamma, term, Units.val_one, mul_one, mul_one]

theorem stationary_even (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F)) (a : ℕ) (ha : 0 < a)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (nu : LocalQuasiCharData F) (hm : nu.conductor = 2*a+1)
    (c : Fˣ) (hc : ord F (c:F) = ((-((2*a : ℕ):ℤ)):WithTop ℤ))
    (hlin : ∀ u ∈ unitFiltration F (a+1), nu.character u = psi.character ((c:F)*((u:F)-1)))
    (Gamma : AdmissibleGamma F nu psi) :
    letI := residueFieldFintype F
    deltaFinite nu psi Gamma = (Real.sqrt (residueCard F:ℝ) : ℂ)⁻¹ *
      ∑ z : ResidueField F, term F psi nu.character c (digitUnit F rho hrho a ha z) := by
  letI := residueFieldFintype F
  have hl : 1 < nu.conductor := by omega
  let hr := lamprechtFormula_stationaryDepth F nu a 1 (by omega) hm hl
  have hb : ord F (((Gamma : Fˣ) : F) * (c : F)) = 0 := by
    rw [ord_mul, Gamma.property, hc, hpsi]
    norm_cast
    omega
  let b : lattice F ((nu.conductor : ℤ) - (nu.conductor : ℤ)) :=
    ⟨((Gamma : Fˣ) : F) * (c : F), by rw [mem_lattice, hb, sub_self]; simp⟩
  have hclass : latticeQuotientMk F (sub_le_sub_left hr.int_le_conductor (nu.conductor : ℤ)) b =
      stationaryNumeratorClass F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property := by
    apply (latticeQuotientMk_eq_stationaryNumeratorClass_iff
      F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property b).mpr
    intro x
    have hu := hlin (positiveUnitOfLattice F hr.pos x) (positiveUnitOfLattice F hr.pos x).property
    have harg : (b : F) * (x : F) / ((Gamma : Fˣ) : F) = (c : F) * (x : F) := by
      dsimp [b]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [harg]
    simpa only [coe_positiveUnitOfLattice, add_sub_cancel_left] using hu
  have hrep : lamprechtStationaryRepresentativeUnit F nu psi hr Gamma b hclass =
      (Gamma : Fˣ) * c := by
    apply Units.ext
    rfl
  have hfactor : (nu.character (Gamma : Fˣ) : ℂ) *
      lamprechtElementaryFactor F nu psi Gamma ((Gamma : Fˣ) * c) =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) := by
    rw [lamprechtElementaryFactor]
    have harg : ((((Gamma : Fˣ) * c : Fˣ) : F) / ((Gamma : Fˣ) : F)) = (c : F) := by simp
    rw [harg]
    simp only [map_mul, Units.val_mul]
    field_simp [Units.ne_zero (nu.character (Gamma : Fˣ)), Units.ne_zero (nu.character c)]
  have hn : (rho : F) ≠ 0 := (ord_ne_top_iff F).mp (by rw [ord_uniformizer F hrho]; simp)
  let δ := (Units.mk0 (rho : F) hn) ^ a
  have hδ : ord F (δ : F) = ((a : ℤ) : WithTop ℤ) := by
    change ord F ((rho : F) ^ a) = _
    rw [ord_pow, ord_uniformizer F hrho]
    simp
  let H := lamprechtHasseFunction F nu psi a hm hl Gamma δ hδ b hclass
  have hterm (z : ResidueField F) :
      term F psi nu.character c (digitUnit F rho hrho a ha z) =
        (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) * H z := by
    rw [term_split, digitUnit_val, add_sub_cancel_left]
    have harg : (b : F) * (δ : F) * (teichmuller F z : F) / ((Gamma : Fˣ) : F) =
        (c : F) * ((rho : F) ^ a * (teichmuller F z : F)) := by
      dsimp [b, δ]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [← harg, term, Units.val_one, mul_one, mul_one]
    rfl
  have hnorm := lamprechtOdd_hasseSum_norm F nu psi a hm hl Gamma δ hδ b hclass
  have hne := lamprechtOdd_hasseSum_ne_zero F nu psi a hm hl Gamma δ hδ b hclass
  rw [lamprechtOdd F nu psi a hm hl Gamma δ hδ b hclass, hrep, hfactor,
    HasseFunction.sumPhase, phase_of_ne_zero hne, hnorm, div_eq_mul_inv]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  change _ * (H.sum * _) = _ * (_ * H.sum)
  ring

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)

private theorem ord_cast (n : ℕ) (hn : ¬ residueCharacteristic F ∣ n) : ord F (n : F) = 0 := by
  have hnn : 0 ≤ ord F (n : F) :=
    (ord_nonneg_iff_mem_integer F _).mpr (show (n : F) ∈ ringOfIntegers F by simp)
  have hnot : ¬ (n : F) ∈ lattice F 1 := by
    intro h
    have hr := (residueMap_eq_zero_iff F (n : ringOfIntegers F)).mpr h
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField F) (residueCharacteristic F)] at hr
    exact hn hr
  rw [mem_lattice, not_le] at hnot
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hnot.trans_le le_top))
  rw [← ha] at hnn hnot ⊢
  norm_cast at hnn hnot ⊢
  omega

include ht

/-- The degree is a unit, so the trace on integral elements is onto. -/
theorem trace_image_zero :
    Algebra.trace F E '' (lattice E 0 : Set E) = (lattice F 0 : Set F) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ht := TameHighNorm.coefficient_bound F E _ rfl x 0 hx 1 Module.finrank_pos
    rw [elementarySymmetric_one, trace_apply] at ht
    exact lattice_antitone F (by positivity) ht
  · intro hy
    let n := Module.finrank F E
    have hn : ord F (n : F) = 0 := ord_cast F n ht
    have hn0 : (n : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [hn])
    refine ⟨algebraMap F E (y / n), ?_, ?_⟩
    · have hmem : y / (n : F) ∈ lattice F 0 := by
        rw [div_mem_lattice_iff F _ _ 0 _ hn, add_zero]
        exact hy
      change algebraMap F E (y / (n : F)) ∈ lattice E 0
      rw [mem_lattice, ord_algebraMap]
      simpa using nsmul_le_nsmul_right ((mem_lattice F).mp hmem) (ramificationIndex F E)
    · rw [Algebra.trace_algebraMap, nsmul_eq_mul]
      exact mul_div_cancel₀ y hn0

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

include hψ

/-- A degree prime to the residue characteristic preserves additive conductor minus one. -/
theorem trace_conductor : (traceAddCharData F E ψ).conductor = -1 := by
  apply (traceAddCharData F E ψ).isConductor.unique
  apply IsAdditiveConductor.of_boundary
  · rw [neg_neg]
    intro x hx
    rw [traceAddCharData_apply]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    simpa using (TameHighNorm.norm_bounds F E _ rfl 0 x (by simpa using hx)).1
  · rw [neg_neg, sub_self]
    intro hvan
    obtain ⟨y, hy, hne⟩ := ψ.isConductor.exists_ne_one_of_lt (r := 0) (by omega)
    have hmem : y ∈ Algebra.trace F E '' (lattice E 0 : Set E) := by
      rw [trace_image_zero F E ht]
      exact hy
    obtain ⟨x, hx, rfl⟩ := hmem
    exact hne (hvan x hx)

end

end GL3LLC.LocalRam
