import GL3LLC.LocalWeilEpsilon
import GL3LLC.StationaryNormalizedCubicLocalConstant
import GL3LLC.IwahoriDeterminantPhase

/-!
# Variation of the local constant of a wild line

We work with the actual rank-one finite-sum formula. The character to
be twisted can have arbitrary additive conductor in the FML convention.
For a multiplier of conductor k+1 it suffices to know a coefficient
only on the layer d-k, where d is the Swan conductor of the wild line.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.DeligneHenniart

open StationaryNormalizedCubicLocalConstant StationaryQuadraticConductor
open LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Deligne–Henniart, Inventiones 64 (1981), Theorem 4.6 and Lemma 4.7,
p. 110, applied to V = μ and W = χ − 1. The break bound on W is
max(0,a(χ)-1) < d/2. We use residue characteristic three, hence
E(x) = 1 + x + x²/2. The virtual dimension is zero, so the measure
drops out. The finite sums are evaluated at the central point.
https://publications.ias.edu/sites/default/files/Number43.pdf -/
axiom variation_line (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (μ χ χμ : LocalQuasiCharData F)
    (hprod : χμ.character = χ.character * μ.character)
    (d : ℕ) (hd : μ.conductor = d + 1) (hgap : 2 * (χ.conductor - 1) < d)
    (a : Fˣ) (hE : ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + x^2/2 → μ.character u = ψ.character ((a:F) * x))
    (Γ : AdmissibleGamma F μ ψ) (Γ' : AdmissibleGamma F χμ ψ) :
    deltaFinite χμ ψ Γ' = (χ.character a : ℂ)⁻¹ * deltaFinite μ ψ Γ

variable (ψ : LocalAddCharData F) (μ : LocalQuasiCharData F) (d : ℕ)
  (hd : μ.conductor = d+1)

include hd in
/-- The ordinary coefficient, also for a character pulled back by norm
with the trace additive character, using the FML stationary numerator. -/
theorem exists_coefficient (hpos : 0 < d) :
    ∃ a : Fˣ, ord F (a:F) = ((-((μ.conductor:ℤ) + ψ.conductor)):WithTop ℤ) ∧
      ∀ u : Fˣ, u ∈ unitFiltration F (d/2+1) →
        μ.character u = ψ.character ((a:F) * ((u:F)-1)) := by
  have hr : IsLamprechtStationaryDepth μ.conductor (d/2+1) := by
    rw [show d/2+1 = μ.conductor/2 + μ.conductor%2 by omega]
    exact lamprechtFormula_stationaryDepth F μ _ _ (by omega) (by omega) (by omega)
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := μ) (ψ := ψ)
  obtain ⟨w, hw⟩ := latticeQuotientMk_surjective F
    (sub_le_sub_left hr.int_le_conductor (μ.conductor:ℤ))
    (stationaryNumeratorClass F μ ψ (μ.conductor:ℤ) hr Γ Γ.property)
  let t := lamprechtStationaryRepresentativeUnit F μ ψ hr Γ w hw
  refine ⟨t / (Γ:Fˣ), ?_, ?_⟩
  · rw [Units.val_div_eq_div_val, ord_div,
      lamprechtStationaryRepresentativeUnit_ord F μ ψ hr Γ w hw, Γ.property]
    simp
  · intro u hu
    let x : lattice F ((d/2+1:ℕ):ℤ) := ⟨(u:F)-1, unit_displacement_mem F (by omega) hu⟩
    have hs := (latticeQuotientMk_eq_stationaryNumeratorClass_iff F μ ψ
      (μ.conductor:ℤ) hr Γ Γ.property w).mp hw x
    have he : (positiveUnitOfLattice F hr.pos x).val = u := by
      apply Units.ext
      rw [coe_positiveUnitOfLattice]
      change 1 + ((u:F)-1) = _
      ring
    rw [he] at hs
    rw [hs, Units.val_div_eq_div_val, lamprechtStationaryRepresentativeUnit_coe]
    change ψ.character ((w:F) * ((u:F) - 1) / ((Γ:Fˣ):F)) = _
    congr 1
    ring

include hd in
theorem truncated (hchar : residueCharacteristic F = 3)
    (a : Fˣ) (ha : ∀ u : Fˣ, u ∈ unitFiltration F (d/2+1) →
        μ.character u = ψ.character ((a:F) * ((u:F)-1))) :
    ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + x^2/2 → μ.character u = ψ.character ((a:F) * x) := by
  intro u x hx hu
  have h2 : ord F (2:F) = 0 := ord_natCast_eq_zero_of_lt_residueCharacteristic F
    (by norm_num) (by rw [hchar]; norm_num)
  have hy : x^2 / 2 ∈ lattice F (μ.conductor:ℤ) := by
    rw [div_mem_lattice_iff F _ _ _ _ h2, pow_two]
    exact lattice_antitone F (by omega) (mul_mem_lattice F hx hx)
  let v := principalUnitOf F (d/2) x hx
  have hv : v ∈ unitFiltration F (d/2+1) := principalUnitOf_mem F _ _ _
  have hv' : (v:F) = 1+x := rfl
  have hu' : u ∈ unitFiltration F (d/2+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,hu,add_assoc,add_sub_cancel_left]
    exact add_mem_lattice F hx (lattice_antitone F (by omega) hy)
  have hdiv : u / v ∈ unitFiltration F μ.conductor := by
    apply (div_mem_unitFiltration_iff_congruentAtDepth F _ _ _
      (unitFiltration_le_unitGroup F _ hu') (unitFiltration_le_unitGroup F _ hv)).2
    rw [congruentAtDepth_iff_sub_mem_lattice,hu,hv',add_sub_cancel_left]
    exact hy
  have h := μ.isConductor.trivial _ hdiv
  rw [map_div,div_eq_one] at h
  rw [h,ha _ hv,hv',add_sub_cancel_left]

include hd in
/-- Evaluation on the multiplier only sees the shallower of the two
available coefficients up to depth a(χ). -/
theorem coefficient_value (χ : LocalQuasiCharData F) (j : ℕ)
    (hj : d/2+1 ≤ j) (hn : j + (χ.conductor-1) ≤ d)
    (a c : Fˣ) (ho : ord F (a:F) = ((-((μ.conductor:ℤ) + ψ.conductor)):WithTop ℤ))
    (ha : ∀ u : Fˣ, u ∈ unitFiltration F (d/2+1) →
      μ.character u = ψ.character ((a:F) * ((u:F)-1)))
    (hc : ∀ u : Fˣ, u ∈ unitFiltration F j →
      μ.character u = ψ.character ((c:F) * ((u:F)-1))) :
    χ.character c = χ.character a := by
  have hdiff := pairing_agreement_sub_mem_lattice F ψ (ψ.conductor+1) j (by omega)
    (a:F) (c:F) (by
      intro y hy
      let u := positiveUnitOfLattice F (show 0 < j by omega) ⟨y,hy⟩
      have he : (u.val:F) - 1 = y := by
        rw [show (u.val:F) = 1+y from coe_positiveUnitOfLattice F _ _, add_sub_cancel_left]
      rw [← he, ← hc u.val u.property, ← ha u.val (unitFiltration_antitone F hj u.property)])
  have hdiv : c / a ∈ unitFiltration F (d-j+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_div_eq_div_val,
      div_sub_one a.ne_zero, div_mem_lattice_iff F _ _ _ _ ho]
    apply lattice_antitone F _ hdiff
    change -((μ.conductor:ℤ) + ψ.conductor) + ((d-j+1:ℕ):ℤ) ≤ 1 - (ψ.conductor+1) - j
    omega
  have h := χ.isConductor.trivial _ (unitFiltration_antitone F (by omega) hdiv)
  rwa [map_div,div_eq_one] at h

include hd in
/-- Apply the classical line theorem at a full half-depth coefficient,
then replace it by the norm coefficient using additive duality. -/
theorem high_line (hchar : residueCharacteristic F = 3)
    (χ χμ : LocalQuasiCharData F) (hprod : χμ.character = χ.character * μ.character)
    (hgap : 2 * (χ.conductor - 1) < d)
    (j : ℕ) (hj : d/2+1 ≤ j) (hn : j + (χ.conductor-1) ≤ d)
    (c : Fˣ) (hc : ∀ u : Fˣ, u ∈ unitFiltration F j →
      μ.character u = ψ.character ((c:F) * ((u:F)-1)))
    (Γ : AdmissibleGamma F μ ψ) (Γ' : AdmissibleGamma F χμ ψ) (s : ℂ) :
    lineEpsilon F χμ ψ Γ' s = (χ.character c : ℂ)⁻¹ * lineEpsilon F μ ψ Γ s := by
  obtain ⟨a,ho,ha⟩ := exists_coefficient F ψ μ d hd (by omega)
  have hval := coefficient_value F ψ μ d hd χ j hj hn a c ho ha hc
  have hcond : χμ.conductor = μ.conductor := by
    apply χμ.isConductor.unique
    rw [hprod]
    exact χ.isConductor.mul_of_lt μ.isConductor (by omega)
  rw [lineEpsilon, lineEpsilon, hcond, hval, variation_line F hchar ψ μ χ χμ hprod d hd hgap a
    (truncated F ψ μ d hd hchar a ha) Γ Γ', mul_assoc]

end GL3LLC.DeligneHenniart
