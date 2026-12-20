import GL3LLC.CyclicRegularInduction
import LanglandsFirstMainLemma.Ramification.UnramifiedCompatibility

/-!
# Rectifiers and regularity for the unramified cubic family

The norm on residues raises a unit to the power `1 + q + q²` after
extension back to the larger field. This exponent is odd, so a tame
character of fourth power one that kills base scalars must kill all
units. The ramification index one then handles arbitrary elements.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open BoundaryCharacterAction

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)

local notation "ι" => algebraMap F L
local notation "ιˣ" => Units.map (RingHom.toMonoidHom (algebraMap F L))

private theorem cubic_exponent_coprime (q : ℕ) : Nat.Coprime 4 (1 + q + q^2) := by
  change Nat.Coprime (2^2) _
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_two_left, Nat.odd_iff, pow_two, Nat.add_mod, Nat.add_mod 1 q, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h]

omit [IsGalois F L] in
include hres in
private theorem cubic_unit_norm (he : ramificationIndex F L = 1)
    (u : Lˣ) (hu : ord L (u : L) = 0) :
    let q := Nat.card (ResidueField F)
    u ^ (1 + q + q^2) / ιˣ (normUnits F L u) ∈ unitFiltration L 1 := by
  let q := Nat.card (ResidueField F)
  let n := 1 + q + q^2
  let a : ringOfIntegers L := ⟨(u : L), (ord_nonneg_iff_mem_integer L _).mp hu.ge⟩
  let b := algebraMap (ringOfIntegers F) (ringOfIntegers L) (integralNorm F L a)
  have hnorm : residueMap L (a^n) = residueMap L b := by
    have hb : extensionResidueMap F L (residueMap F (integralNorm F L a)) =
        residueMap L b :=
      Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (ValuativeRel.valuation F) (ValuativeRel.valuation L) (integralNorm F L a)
    rw [map_pow, ← hb, ← residue_norm F L he]
    have h := FiniteField.algebraMap_norm_eq_pow_sum (ResidueField F) (ResidueField L)
      (residueMap L a)
    rw [← residueDegree_eq_finrank_residueField F L, hres] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      n, q] using h.symm
  have hb : (b : L) = (ιˣ (normUnits F L u) : L) := by
    change ι (integralNorm F L a : F) = ι (normUnits F L u : F)
    rw [coe_integralNorm, coe_normUnits]
  have ho : ord L (ιˣ (normUnits F L u) : L) = ((0 : ℤ) : WithTop ℤ) := by
    change ord L (ι (normUnits F L u : F)) = _
    rw [ord_algebraMap, coe_normUnits, ord_norm, hu, smul_zero, smul_zero, WithTop.coe_zero]
  have hx := (residueMap_eq_residueMap_iff L _ _).mp hnorm
  rw [Subring.coe_pow, hb] at hx
  change u^n / ιˣ (normUnits F L u) ∈ unitFiltration L 1
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice L 0, Units.val_div_eq_div_val,
    Units.val_pow_eq_pow_val, div_sub_one (ιˣ (normUnits F L u)).ne_zero,
    div_mem_lattice_iff L _ _ 0 _ ho]
  exact hx

omit [IsGalois F L] in
include hdeg hres in
/-- The essentially tame rectifier of an unramified cubic pair is trivial. -/
theorem unramified_rectifier (μ : ContinuousQuasiChar L) (hμ : μ^4 = 1)
    (ht : ∀ u ∈ unitFiltration L 1, μ u = 1) (hF : ∀ x : Fˣ, μ (ιˣ x) = 1) : μ = 1 := by
  have he : ramificationIndex F L = 1 := by
    rw [finrank_eq_ramificationIndex_mul_residueDegree, hres] at hdeg
    omega
  have hunit (u : Lˣ) (hu : ord L (u : L) = 0) : μ u = 1 := by
    let q := Nat.card (ResidueField F)
    have hn := ht _ (cubic_unit_norm F L hres he u hu)
    rw [map_div, map_pow, hF, div_one] at hn
    have h4 : μ u ^ 4 = 1 := by rw [← ContinuousQuasiChar.pow_apply, hμ]; rfl
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_one
    rw [← (cubic_exponent_coprime q).gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one hn)
  apply ContinuousMonoidHom.ext
  intro u
  obtain ⟨a, ha⟩ := exists_ord_eq F (unitOrder L u)
  have hne : a ≠ 0 := (ord_ne_top_iff F).mp (by rw [ha]; exact WithTop.coe_ne_top)
  let v := Units.mk0 a hne
  have hu : ord L (↑(u / ιˣ v) : L) = 0 := by
    rw [Units.val_div_eq_div_val, ord_div]
    change ord L (u : L) - ord L (ι a) = 0
    rw [ord_algebraMap, he, one_nsmul, ha, ord_coe_eq_unitOrder,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  have h := hunit _ hu
  rw [map_div, hF, div_one] at h
  exact h

include hdeg in
theorem regular_conductor_pos (ξ : LocalQuasiCharData L) (hξ : Regular F L ξ.character) :
    0 < ξ.conductor := by
  letI : Nontrivial (L ≃ₐ[F] L) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank, hdeg]; decide)
  obtain ⟨g, hg⟩ := exists_ne (1 : L ≃ₐ[F] L)
  by_contra! hn
  have hzero : ξ.conductor = 0 := Nat.eq_zero_of_le_zero hn
  apply hξ g hg
  apply ContinuousMonoidHom.ext
  intro u
  rw [pull_apply, ← div_eq_one, ← map_div]
  apply ξ.isConductor.trivial
  rw [hzero, unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val,
    ord_div]
  change ord L (g (u : L)) - ord L (u : L) = 0
  rw [ord_galoisConjugate F L, ord_coe_eq_unitOrder,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]

include hdeg in
theorem regular_ne_compNorm (ξ : ContinuousQuasiChar L) (hξ : Regular F L ξ)
    (ν : ContinuousQuasiChar F) : ξ ≠ ν.compNorm := by
  letI : Nontrivial (L ≃ₐ[F] L) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank, hdeg]; decide)
  obtain ⟨g, hg⟩ := exists_ne (1 : L ≃ₐ[F] L)
  intro he
  apply hξ g hg
  rw [he, pull_compNorm F L]

end GL3LLC.LocalWeil
