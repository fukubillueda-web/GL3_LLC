import GL3LLC.CubicNormResidue
import GL3LLC.MixedDepressed

/-!
# Cubic norm calculations for automorphic self-twists

At levels below b, a different exponent at least 2b + 2 forces the
linear and quadratic terms of the principal-unit norm into the next
layer. The remaining cubic term realizes all residue digits. We also
compute the exact norm on the quadratic test elements for a depressed
cubic parameter.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicLowNorm

open StationaryQuadraticConductor

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3) (w b : ℕ) (hw : 2 * b ≤ w)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (hderiv : ord E (Polynomial.aeval (pi : E)
    (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d + 1)
  (hpos : 0 < d) (hlow : d < b)

include hdeg hres hw hpi hderiv hlow

private theorem trace_mem {x : E} (hx : x ∈ lattice E (d : ℤ)) :
    Algebra.trace F E x ∈ lattice F ((d + 1 : ℕ) : ℤ) := by
  apply lattice_antitone F (show ((d + 1 : ℕ) : ℤ) ≤ ((d : ℤ) + (w + 2)) / 3 by omega)
  change Algebra.trace F E x ∈ (lattice F _ : Set F)
  rw [← CubicTraceImage.trace_lattice_eq F E hdeg hres pi hpi ((w : ℤ) + 2) hderiv]
  exact ⟨x, hx, rfl⟩

include hchar

/-- In the first nonconstant layer only the cubic norm contributes. -/
theorem norm_error {x : E} (hx : x ∈ lattice E (d : ℤ)) :
    Algebra.norm F (1 + x) - 1 - Algebra.norm F x ∈ lattice F ((d + 1 : ℕ) : ℤ) := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne := (ord_ne_top_iff F).mp (show ord F (2 : F) ≠ ⊤ by simp [h2])
  have ht := trace_mem F E hdeg hres w b hw pi hpi hderiv d hlow hx
  have hx2 : x ^ 2 ∈ lattice E (d : ℤ) := by
    rw [pow_two]
    exact lattice_antitone E (by omega) (mul_mem_lattice E hx hx)
  have hs := trace_mem F E hdeg hres w b hw pi hpi hderiv d hlow hx2
  have hq : ((Algebra.trace F E x) ^ 2 - Algebra.trace F E (x ^ 2)) / 2 ∈
      lattice F ((d + 1 : ℕ) : ℤ) := by
    rw [div_mem_lattice_iff F _ _ 0 _ h2, zero_add, pow_two (Algebra.trace F E x)]
    exact sub_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F ht ht)) hs
  rw [StationaryCubicNormExpansion.norm_one_add_cubic F E hdeg h2ne]
  convert add_mem_lattice F ht hq using 1
  ring

/-- The norm sends the layer immediately above d into the corresponding
base layer. This includes d + 1 = b. -/
theorem norm_mem (u : Eˣ) (hu : u ∈ unitFiltration E (d + 1)) :
    normUnits F E u ∈ unitFiltration F (d + 1) := by
  have hx := unit_displacement_mem E (Nat.succ_pos d) hu
  have hn : Algebra.norm F ((u : E) - 1) ∈ lattice F ((d + 1 : ℕ) : ℤ) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul]
    exact hx
  have he := norm_error F E hdeg hres hchar w b hw pi hpi hderiv d hlow
    (lattice_antitone E (by omega) hx)
  have ht := add_mem_lattice F he hn
  rw [sub_add_cancel, add_sub_cancel] at ht
  rwa [mem_unitFiltration_succ_iff_sub_mem_lattice, coe_normUnits, norm_apply]

omit hw hderiv hlow [Algebra.IsSeparable F E] in
/-- At any nonnegative level, the norm of a single term [a]π^d
realizes any prescribed digit relative to Nm(π)^d. -/
theorem norm_digit {y : F} (hy : y ∈ lattice F (d : ℤ)) :
    ∃ x ∈ lattice E (d : ℤ),
      Algebra.norm F x - y ∈ lattice F ((d + 1 : ℕ) : ℤ) := by
  letI : CharP (ResidueField F) 3 := by
    have hc : ringChar (ResidueField F) = 3 := hchar
    exact hc ▸ ringChar.charP _
  let p := Algebra.norm F (pi : E)
  have hp : ord F (p ^ d) = ((d : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer F (CubicNormResidue.norm_uniformizer F E hres _ hpi)]
    simp
  have hy' : y / p ^ d ∈ lattice F 0 := by
    rw [div_mem_lattice_iff F _ _ _ 0 hp, add_zero]
    exact hy
  let t : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp hy'⟩
  obtain ⟨a, ha⟩ : ∃ a : ResidueField F, a ^ 3 = residueMap F t := by
    simpa only [frobenius_def] using surjective_frobenius (ResidueField F) 3 (residueMap F t)
  let z := teichmuller F a
  have hz : algebraMap F E (z : F) ∈ lattice E 0 := (mem_lattice_zero_iff E).mpr
    (algebraMap (ringOfIntegers F) (ringOfIntegers E) z).property
  have hπ : (pi : E) ^ d ∈ lattice E (d : ℤ) := by
    rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
    simp
  refine ⟨algebraMap F E (z : F) * (pi : E) ^ d, ?_, ?_⟩
  · simpa only [zero_add] using mul_mem_lattice E hz hπ
  have hresidue : residueMap F (z ^ 3) = residueMap F t := by
    rw [map_pow, residueMap_teichmuller, ha]
  have ht := mul_mem_lattice F ((residueMap_eq_residueMap_iff F _ _).mp hresidue)
    ((mem_lattice F).mpr hp.ge)
  have ht' : (t : F) * p ^ d = y :=
    div_mul_cancel₀ _ ((ord_ne_top_iff F).mp (by rw [hp]; exact WithTop.coe_ne_top))
  rw [Subring.coe_pow, sub_mul, ht', show 1 + (d : ℤ) = ((d + 1 : ℕ) : ℤ) by omega] at ht
  rw [map_mul, map_pow, Algebra.norm_algebraMap, hdeg]
  exact ht

include hpos

/-- The induced map of the d-th principal-unit quotients is onto. -/
theorem exists_norm_congruent (v : Fˣ) (hv : v ∈ unitFiltration F d) :
    ∃ u ∈ unitFiltration E d, normUnits F E u / v ∈ unitFiltration F (d + 1) := by
  obtain ⟨x, hx, he⟩ := norm_digit F E hdeg hres hchar pi hpi d (unit_displacement_mem F hpos hv)
  let u := positiveUnitOfLattice E hpos ⟨x, hx⟩
  have hu : (u.val : E) = 1 + x := coe_positiveUnitOfLattice E hpos _
  have hn : normUnits F E u.val ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, norm_apply, ord_norm, hres, one_nsmul]
    exact (mem_unitGroup_iff_ord_eq_zero E _).mp (unitFiltration_le_unitGroup E d u.property)
  refine ⟨u.val, u.property, ?_⟩
  rw [div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ hn (unitFiltration_le_unitGroup F d hv),
    congruentAtDepth_iff_sub_mem_lattice, coe_normUnits, norm_apply, hu]
  convert add_mem_lattice F (norm_error F E hdeg hres hchar w b hw pi hpi hderiv d hlow hx) he
    using 1
  ring

variable [IsTopologicalRing F] [IsModuleTopology F E]

include hd in
/-- Pullback through the cubic norm preserves a positive Swan exponent
strictly below b. -/
theorem low_norm : IsMultiplicativeConductor E ν.character.compNorm (d + 1) := by
  have hν : IsMultiplicativeConductor F ν.character (d + 1) := hd ▸ ν.isConductor
  apply IsMultiplicativeConductor.of_succ_boundary
  · intro u hu
    exact hν.trivial _ (norm_mem F E hdeg hres hchar w b hw pi hpi hderiv d hlow u hu)
  intro hvan
  apply hν.not_trivialOnPredecessor
  intro v hv
  obtain ⟨u, hu, hc⟩ := exists_norm_congruent F E hdeg hres hchar w b hw pi hpi hderiv
    d hpos hlow v hv
  have he := hν.trivial _ hc
  rw [map_div, div_eq_one] at he
  exact he.symm.trans (hvan u hu)

end GL3LLC.AutomorphicLowNorm

namespace GL3LLC.CubicParameter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (N s : F) (he : A.Depressed N s)

local notation "ι" => algebraMap F A.E

include hp he

/-- Homogenize the norm polynomial of β + c. -/
theorem depressed_norm_linear (u v : F) :
    Algebra.norm F (ι u * A.β + ι v) = N * u ^ 3 + s * v * u ^ 2 + v ^ 3 := by
  by_cases hu : u = 0
  · simp [hu, Algebra.norm_algebraMap, A.degree]
  have ht : ι u * A.β + ι v = ι u * (A.β + ι (v / u)) := by
    rw [mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [ht, map_mul, Algebra.norm_algebraMap, A.degree, A.depressed_norm hp N s he]
  field_simp

/-- Multiply the quadratic test element by β and use the depressed
equation to reduce to a linear combination of 1 and β. -/
theorem depressed_norm_quadratic (z : F) :
    Algebra.norm F (1 + ι z * A.β ^ 2) = 1 - 2 * s * z + s ^ 2 * z ^ 2 + N ^ 2 * z ^ 3 := by
  have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
  have hn : Algebra.norm F A.β = N := by
    simpa using A.depressed_norm hp N s he 0
  have hmul : (1 + ι z * A.β ^ 2) * A.β = ι (1 - s * z) * A.β + ι (N * z) := by
    rw [map_sub, map_one, map_mul, map_mul]
    unfold Depressed at he
    linear_combination ι z * he
  apply mul_right_cancel₀ ((Algebra.norm_ne_zero_iff (R := F)).mpr hβ)
  rw [← map_mul, hmul, A.depressed_norm_linear hp N s he, hn]
  ring

end GL3LLC.CubicParameter
