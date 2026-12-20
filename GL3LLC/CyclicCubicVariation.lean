import GL3LLC.CubicIwahoriBasis
import GL3LLC.CubicResidueData
import GL3LLC.StationaryQuadraticConductor

/-!
# Filtration and leading digits for cubic conjugation

The uniformizer quotient r = g(π)/π controls the change of each term
in the basis 1, π, π². If r − 1 starts in degree b, then g − 1 raises
each lattice by b. On degree b the leading digit of g(x)/x − 1 is
obtained by multiplying the digit of x − 1 by b times the digit of r − 1.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CyclicCubicVariation

open CubicIwahoriBasis CubicResidueData StationaryQuadraticConductor

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (g : E ≃ₐ[F] E) (b : ℕ) (hb : 0 < b)
  (hbreak : ord E (g (pi : E) / (pi : E) - 1) = ((b : ℤ) : WithTop ℤ))

local notation "r" => g (pi : E) / (pi : E)
local notation "ι" => algebraMap F E
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers E)
local notation:max "T" z:max => (algebraMap F E (teichmuller F z : F))

include hb in
private theorem power_linear (x : E) (hx : x - 1 ∈ lattice E (b : ℤ)) (n : ℕ) :
    x ^ n - 1 ∈ lattice E (b : ℤ) ∧
    x ^ n - 1 - (n : E) * (x - 1) ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcross := mul_mem_lattice E ih.1 hx
    constructor
    · convert add_mem_lattice E (add_mem_lattice E ih.1 hx)
        (lattice_antitone E (by omega) hcross) using 1
      ring
    · convert add_mem_lattice E ih.2 (lattice_antitone E (by omega) hcross) using 1
      push_cast
      ring

include hpi in
private theorem power_order (n : ℕ) :
    ord E ((pi : E) ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [ord_pow, ord_uniformizer E hpi]
  simp

omit [Module.Finite F E] in
private theorem residue_base (x : ringOfIntegers F) :
    residueMap E (ι₀ x) = extensionResidueMap F E (residueMap F x) :=
  (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation E) x).symm

include hdeg hres in
private theorem residue_lift (x : ringOfIntegers E) :
    (x : E) - T ((commonResidue F E hdeg hres).symm (residueMap E x)) ∈ lattice E 1 := by
  apply (residueMap_eq_residueMap_iff E x (ι₀ (teichmuller F _))).mp
  rw [residue_base, residueMap_teichmuller, ← commonResidue_apply F E hdeg hres,
    RingEquiv.apply_symm_apply]

include hdeg hres hpi in
private theorem basis_term {i : ℤ} {y : E} (hy : y ∈ lattice E i) (j : Fin 3) :
    let B := basis F E hdeg hres pi hpi
    B.repr y j • B j ∈ lattice E i := by
  let B := basis F E hdeg hres pi hpi
  have hc : B.repr y j ∈ lattice F ((i + j.val) / 3) :=
    (CubicIwahoriBasis.mem_lattice_iff F E hdeg hres pi hpi i y).mp hy j
  have ht := nsmul_le_nsmul_right ((mem_lattice F).mp hc) 3
  have hs : ord E (B.repr y j • B j) =
      3 • ord F (B.repr y j) + ((2 - (j.val : ℤ) : ℤ) : WithTop ℤ) := by
    rw [Algebra.smul_def, ord_mul, ord_algebraMap, ramification_three F E hdeg hres,
      ord_basis]
  rw [mem_lattice, hs]
  refine le_trans ?_ (add_le_add_left ht _)
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul]
  norm_num
  omega

omit [Module.Finite F E] in
private theorem lift_integral (z : ResidueField F) : T z ∈ lattice E 0 :=
  (mem_lattice_zero_iff E).mpr (ι₀ (teichmuller F z)).property

omit [Module.Finite F E] in
private theorem lift_product (a z : ResidueField F) :
    T z * ((b : E) * T a) - T ((b : ResidueField F) * a * z) ∈ lattice E 1 := by
  let u : ringOfIntegers F := teichmuller F z * (b * teichmuller F a)
  have he : T z * ((b : E) * T a) = (ι₀ u : E) := by
    change _ = ι (u : F)
    simp only [u, Subring.coe_mul, Subring.coe_natCast, map_mul, map_natCast]
  rw [he]
  apply (residueMap_eq_residueMap_iff E _ (ι₀ (teichmuller F _))).mp
  rw [residue_base, residue_base, residueMap_teichmuller]
  apply congrArg (extensionResidueMap F E)
  simp only [u, map_mul, map_natCast, residueMap_teichmuller]
  ring

include hdeg hres hpi hb in
/-- Every principal unit at level b admits a digit in the base residue field. -/
theorem unit_digit (x : Eˣ) (hx : x ∈ unitFiltration E b) :
    ∃ a : ResidueField F,
      (x : E) - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  have hp := power_order E pi hpi b
  have hm : ((x : E) - 1) / (pi : E) ^ b ∈ lattice E 0 := by
    rw [div_mem_lattice_iff E _ _ _ 0 hp, add_zero]
    exact unit_displacement_mem E hb hx
  let u : ringOfIntegers E := ⟨_, (mem_lattice_zero_iff E).mp hm⟩
  have ht := mul_mem_lattice E (residue_lift F E hdeg hres u) ((mem_lattice E).mpr hp.ge)
  rw [sub_mul, show (u : E) * (pi : E) ^ b = (x : E) - 1 from
    div_mul_cancel₀ _ (pow_ne_zero _ hpi.ne_zero),
    show 1 + (b : ℤ) = ((b + 1 : ℕ) : ℤ) by omega] at ht
  exact ⟨_, ht⟩

include hdeg hres hpi in
/-- Equality modulo the next layer determines the leading digit. -/
theorem digit_unique (x : E) (a c : ResidueField F)
    (ha : x - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ))
    (hc : x - 1 - T c * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ)) : a = c := by
  have hm := sub_mem_lattice E hc ha
  rw [sub_sub_sub_cancel_left, ← sub_mul, Nat.cast_add, Nat.cast_one] at hm
  have ht := (div_mem_lattice_iff E _ _ _ 1 (power_order E pi hpi b)).mpr hm
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hpi.ne_zero)] at ht
  have hv := (residueMap_eq_residueMap_iff E (ι₀ (teichmuller F a))
    (ι₀ (teichmuller F c))).mpr ht
  rw [residue_base, residue_base, residueMap_teichmuller, residueMap_teichmuller] at hv
  exact (commonResidue F E hdeg hres).injective hv

omit [ValuativeExtension F E] [Module.Finite F E] [IsNonarchimedeanLocalField F]
    [ValuativeRel F] [TopologicalSpace F] in
include hb hbreak in
private theorem ratio_unit :
    ∃ x : Eˣ, x ∈ unitFiltration E b ∧ (x : E) = r := by
  let u := positiveUnitOfLattice E hb ⟨_, (mem_lattice E).mpr hbreak.ge⟩
  refine ⟨u.val, u.property, ?_⟩
  exact (coe_positiveUnitOfLattice E hb _).trans (add_sub_cancel _ _)

include hdeg hres hpi hb hbreak

/-- Conjugation by an automorphism of break b raises the filtration
of the additive difference by at least b, including at negative levels. -/
theorem difference {i : ℤ} {y : E} (hy : y ∈ lattice E i) :
    g y - y ∈ lattice E (i + b) := by
  let B := basis F E hdeg hres pi hpi
  have hg : g (pi : E) = r * (pi : E) := (div_mul_cancel₀ _ hpi.ne_zero).symm
  have ht (j : Fin 3) : g (B.repr y j • B j) - B.repr y j • B j ∈ lattice E (i + b) := by
    have hpow := (power_linear E b hb r ((mem_lattice E).mpr hbreak.ge) (2 - j.val)).1
    have hu := mul_mem_lattice E (basis_term F E hdeg hres pi hpi hy j) hpow
    have he : g (B j) = r ^ (2 - j.val) * B j := by
      rw [show B j = _ from basis_apply F E hdeg hres pi hpi j, map_pow]
      exact (congrArg (fun t : E => t ^ (2 - j.val)) hg).trans (mul_pow _ _ _)
    convert hu using 1
    rw [Algebra.smul_def, map_mul, g.commutes, he]
    ring
  rw [← B.sum_repr y, map_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
  exact add_mem_lattice E (add_mem_lattice E (ht 0) (ht 1)) (ht 2)

/-- The fixed scalar lift of a unit's residue removes the constant term. -/
theorem unit_difference {x : Eˣ} (hx : x ∈ unitGroup E) :
    g (x : E) - (x : E) ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  let u : ringOfIntegers E := ⟨x, (mem_lattice_zero_iff E).mp ((mem_lattice E).mpr
    ((mem_unitGroup_iff_ord_eq_zero E x).mp hx).ge)⟩
  have hd := difference F E hdeg hres pi hpi g b hb hbreak
    (residue_lift F E hdeg hres u)
  rw [map_sub, g.commutes, sub_sub_sub_cancel_right,
    show 1 + (b : ℤ) = ((b + 1 : ℕ) : ℤ) by omega] at hd
  exact hd

theorem unit_quotient {x : Eˣ} (hx : x ∈ unitGroup E) :
    g (x : E) / (x : E) - 1 ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  rw [div_sub_one x.ne_zero, div_mem_lattice_iff E _ _ 0 _
    ((mem_unitGroup_iff_ord_eq_zero E x).mp hx), zero_add]
  exact unit_difference F E hdeg hres pi hpi g b hb hbreak hx

theorem principal_quotient {j : ℕ} (hj : 0 < j) {x : Eˣ} (hx : x ∈ unitFiltration E j) :
    g (x : E) / (x : E) - 1 ∈ lattice E ((j + b : ℕ) : ℤ) := by
  have hd := difference F E hdeg hres pi hpi g b hb hbreak (unit_displacement_mem E hj hx)
  rw [map_sub, map_one, sub_sub_sub_cancel_right] at hd
  rw [div_sub_one x.ne_zero, div_mem_lattice_iff E _ _ 0 _
    ((mem_unitGroup_iff_ord_eq_zero E x).mp (unitFiltration_le_unitGroup E j hx)), zero_add,
    Nat.cast_add]
  exact hd

/-- The second quotient of any integral unit belongs to the layer
immediately above 2b. -/
theorem double_quotient {x : Eˣ} (hx : x ∈ unitGroup E) :
    g (g (x : E) / (x : E)) / (g (x : E) / (x : E)) - 1 ∈
      lattice E ((2 * b + 1 : ℕ) : ℤ) := by
  have ht := unit_quotient F E hdeg hres pi hpi g b hb hbreak hx
  let u := positiveUnitOfLattice E (Nat.succ_pos b) ⟨_, ht⟩
  have hu : (u.val : E) = g (x : E) / (x : E) :=
    (coe_positiveUnitOfLattice E (Nat.succ_pos b) _).trans (add_sub_cancel _ _)
  have hs := principal_quotient F E hdeg hres pi hpi g b hb hbreak (Nat.succ_pos b) u.property
  rwa [hu, show (b + 1) + b = 2 * b + 1 by omega] at hs

/-- The leading digit of the uniformizer quotient belongs to the
common residue field and is nonzero by the exact break assumption. -/
theorem exists_digit :
    ∃ a : ResidueField F, a ≠ 0 ∧
      r - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  obtain ⟨x, hx, hq⟩ := ratio_unit F E pi g b hb hbreak
  obtain ⟨a, ha⟩ := unit_digit F E hdeg hres pi hpi b hb x hx
  rw [hq] at ha
  refine ⟨a, ?_, ha⟩
  intro hz
  rw [hz, map_zero, Subring.coe_zero, map_zero, zero_mul, sub_zero, mem_lattice,
    hbreak, WithTop.coe_le_coe] at ha
  omega

variable (a : ResidueField F)
  (ha : g (pi : E) / (pi : E) - 1 - algebraMap F E (teichmuller F a : F) * (pi : E) ^ b ∈
    lattice E ((b + 1 : ℕ) : ℤ))

include ha

/-- The conjugate of the uniformizer quotient has the same leading digit. -/
theorem conjugate_digit :
    g r - 1 - T a * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ) := by
  have ht := difference F E hdeg hres pi hpi g b hb hbreak ((mem_lattice E).mpr hbreak.ge)
  rw [map_sub, map_one, sub_sub_sub_cancel_right] at ht
  convert add_mem_lattice E (lattice_antitone E (by omega) ht) ha using 1
  ring

omit hdeg hres [Module.Finite F E] [ValuativeExtension F E] in
private theorem power_digit :
    g ((pi : E) ^ b) - (pi : E) ^ b - (b : E) * T a * (pi : E) ^ (2 * b) ∈
      lattice E ((2 * b + 1 : ℕ) : ℤ) := by
  have hp := (power_linear E b hb r ((mem_lattice E).mpr hbreak.ge) b).2
  have hn : (b : E) ∈ lattice E 0 := (mem_lattice_zero_iff E).mpr
    (natCast_mem (ringOfIntegers E) b)
  have hlin := add_mem_lattice E hp
    (lattice_antitone E (by omega) (mul_mem_lattice E hn ha))
  have ht := mul_mem_lattice E hlin ((mem_lattice E).mpr (power_order E pi hpi b).ge)
  rw [show ((b + 1 : ℕ) : ℤ) + b = ((2 * b + 1 : ℕ) : ℤ) by omega] at ht
  convert ht using 1
  rw [map_pow, two_mul, pow_add, div_pow]
  field_simp [hpi.ne_zero]
  ring

/-- On the half-depth layer the first nonconstant digit of the quotient
is b times the product of the uniformizer and unit digits. -/
theorem quotient_digit (x : Eˣ) (hx : x ∈ unitFiltration E b) (z : ResidueField F)
    (hz : (x : E) - 1 - T z * (pi : E) ^ b ∈ lattice E ((b + 1 : ℕ) : ℤ)) :
    g (x : E) / (x : E) - 1 - T ((b : ResidueField F) * a * z) * (pi : E) ^ (2 * b) ∈
      lattice E ((2 * b + 1 : ℕ) : ℤ) := by
  let t := (b : ResidueField F) * a * z
  let p := T t * (pi : E) ^ (2 * b)
  have hp := (mem_lattice E).mpr (power_order E pi hpi (2 * b)).ge
  have he := difference F E hdeg hres pi hpi g b hb hbreak hz
  rw [map_sub, map_sub, map_one, map_mul, g.commutes,
    show ((b + 1 : ℕ) : ℤ) + b = ((2 * b + 1 : ℕ) : ℤ) by omega] at he
  have hu := mul_mem_lattice E (lift_integral F E z) (power_digit F E pi hpi g b hb hbreak a ha)
  have hv := mul_mem_lattice E (lift_product F E b a z) hp
  have hd : g (x : E) - (x : E) - p ∈ lattice E ((2 * b + 1 : ℕ) : ℤ) := by
    convert add_mem_lattice E (add_mem_lattice E he (lattice_antitone E (by omega) hu))
      (lattice_antitone E (by omega) hv) using 1
    dsimp [p, t]
    ring
  have hm : p ∈ lattice E ((2 * b : ℕ) : ℤ) :=
    lattice_antitone E (by omega) (mul_mem_lattice E (lift_integral F E t) hp)
  have hcross := mul_mem_lattice E (unit_displacement_mem E hb hx) hm
  rw [div_sub_one x.ne_zero, div_sub' x.ne_zero, div_mem_lattice_iff E _ _ 0 _
    ((mem_unitGroup_iff_ord_eq_zero E x).mp (unitFiltration_le_unitGroup E b hx)), zero_add]
  convert sub_mem_lattice E hd (lattice_antitone E (by omega) hcross) using 1
  dsimp [p, t]
  ring

/-- The second quotient of the uniformizer has digit b·a². -/
theorem double_digit :
    g r / r - 1 - T ((b : ResidueField F) * a ^ 2) * (pi : E) ^ (2 * b) ∈
      lattice E ((2 * b + 1 : ℕ) : ℤ) := by
  obtain ⟨x, hx, hq⟩ := ratio_unit F E pi g b hb hbreak
  rw [← hq, pow_two, ← mul_assoc]
  exact quotient_digit F E hdeg hres pi hpi g b hb hbreak a ha x hx a (by rwa [hq])

end GL3LLC.CyclicCubicVariation
