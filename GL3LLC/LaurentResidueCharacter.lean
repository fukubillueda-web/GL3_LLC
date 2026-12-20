import GL3LLC.CloseLaurent

/-!
# The additive character of a Laurent series field

The residue of `x dt/t` is the constant coefficient of `x`. Composing
that coefficient with the absolute trace to the field of three elements
and its standard additive character gives the local character used in
the Fourier construction.
-/

open LanglandsFirstMainLemma Filter Topology
open scoped LaurentSeries PowerSeries WithZero GL3LLC.CloseFields

namespace GL3LLC.Fourier

open CloseFields CubicResidueData ResidualCharThree

noncomputable section

variable (k : Type) [Field k] [Finite k]

local notation "laurentVal" => (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
local instance : (laurentVal).Compatible := Valuation.Compatible.ofValuation laurentVal

/-- The monomial `t^d` has integer order `d`, including at negative degrees. -/
theorem laurent_ord_monomial (d : ℤ) :
    ord k⸨X⸩ (HahnSeries.single d (1 : k)) = (d : WithTop ℤ) := by
  have h : ord k⸨X⸩ (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
    simpa only [laurentUniformizer, laurentIntegers_coe, HahnSeries.ofPowerSeries_X] using
      laurentUniformizer_ord k
  rw [RatFunc.single_zpow, ord_zpow, h]
  cases d with
  | ofNat m => simp
  | negSucc m => rw [negSucc_zsmul]; simp [Int.negSucc_eq]

/-- Membership in any fractional lattice is equivalent to vanishing of
all coefficients strictly below its index. -/
theorem laurent_mem_lattice_iff (d : ℤ) (x : k⸨X⸩) :
    x ∈ lattice k⸨X⸩ d ↔ ∀ i : ℤ, i < d → x.coeff i = 0 := by
  rw [mem_lattice, ← laurent_ord_monomial k d, ord_le_ord_iff,
    Valuation.Compatible.vle_iff_le (v := laurentVal), LaurentSeries.valuation_single_zpow,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]

theorem coeff_zero_of_mem_lattice {d i : ℤ} {x : k⸨X⸩}
    (hx : x ∈ lattice k⸨X⸩ d) (hi : i < d) : x.coeff i = 0 :=
  (laurent_mem_lattice_iff k d x).mp hx i hi

theorem laurent_coeff_teichmuller (z : k) :
    (teichmuller k⸨X⸩ (laurentResidue k z) : k⸨X⸩).coeff 0 = z := by
  rw [laurent_teichmuller, laurentIntegers_coe, HahnSeries.ofPowerSeries_C]
  exact HahnSeries.coeff_single_same _ _

/-- On integral series the constant term is the residue. -/
theorem laurent_residue_coeff (x : ringOfIntegers k⸨X⸩) :
    laurentResidue k ((x : k⸨X⸩).coeff 0) = residueMap k⸨X⸩ x := by
  obtain ⟨z, hz⟩ := (laurentResidue k).surjective (residueMap k⸨X⸩ x)
  have hm : (x : k⸨X⸩) - teichmuller k⸨X⸩ (laurentResidue k z) ∈ lattice k⸨X⸩ 1 :=
    (residueMap_eq_residueMap_iff _ _ _).mp (by rw [residueMap_teichmuller, hz])
  have hc := coeff_zero_of_mem_lattice k hm (show (0 : ℤ) < 1 by decide)
  rw [HahnSeries.coeff_sub, laurent_coeff_teichmuller, sub_eq_zero] at hc
  rw [hc, hz]

/-- Residue of `x dt/t` at the standard Laurent parameter. -/
def logResidue : k⸨X⸩ →+ k where
  toFun x := x.coeff 0
  map_zero' := HahnSeries.coeff_zero
  map_add' _ _ := HahnSeries.coeff_add

omit [Finite k] in
@[simp] theorem logResidue_apply (x : k⸨X⸩) : logResidue k x = x.coeff 0 := rfl

variable [CharP k 3]

scoped instance laurentResidueCharP : CharP (ResidueField k⸨X⸩) 3 :=
  charP_of_injective_ringHom (f := (laurentResidue k).toRingHom) (laurentResidue k).injective 3

private def laurentChar : AddChar k⸨X⸩ ℂˣ :=
  (absoluteTraceAddCharThreeUnits k standardPsi0).compAddMonoidHom (logResidue k)

private theorem laurentChar_trivial (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ 1) :
    laurentChar k x = 1 := by
  change absoluteTraceAddCharThreeUnits k standardPsi0 (x.coeff 0) = 1
  rw [coeff_zero_of_mem_lattice k hx (show (0 : ℤ) < 1 by decide), AddChar.map_zero_eq_one]

private theorem laurentChar_continuous : Continuous (laurentChar k) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have hsub : Continuous (fun y => y - x) := continuous_id.sub continuous_const
    simpa using hsub.tendsto x
  apply tendsto_const_nhds.congr'
  filter_upwards [h ((lattice_isOpen k⸨X⸩ 1).mem_nhds (zero_mem (lattice k⸨X⸩ 1)))] with y hy
  have he := laurentChar_trivial k (y - x) hy
  rw [AddChar.map_sub_eq_div, div_eq_one] at he
  exact he.symm

/-- The normalized Fourier character of the Laurent series field. -/
def laurentPsi : LocalAddCharData k⸨X⸩ where
  character := ⟨laurentChar k, laurentChar_continuous k⟩
  conductor := -1
  isConductor := by
    apply IsAdditiveConductor.of_boundary
    · rw [neg_neg]
      exact laurentChar_trivial k
    · rw [neg_neg, sub_self]
      intro hvan
      letI := ZMod.algebra k 3
      obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 3) k 1
      let t := teichmuller k⸨X⸩ (laurentResidue k x)
      have h : laurentChar k (t : k⸨X⸩) = 1 :=
        hvan _ ((mem_lattice_zero_iff _).mpr t.property)
      have hh : ZMod.stdAddChar (Algebra.trace (ZMod 3) k ((t : k⸨X⸩).coeff 0)) = 1 :=
        congrArg Units.val h
      rw [show (t : k⸨X⸩).coeff 0 = x from laurent_coeff_teichmuller k x, hx,
        ← (ZMod.stdAddChar (N := 3)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at hh
      exact one_ne_zero hh

@[simp] theorem laurentPsi_conductor : (laurentPsi k).conductor = -1 := rfl

theorem laurentPsi_units (x : k⸨X⸩) :
    (laurentPsi k).character x = absoluteTraceAddCharThreeUnits k standardPsi0 (x.coeff 0) := rfl

theorem laurentPsi_apply (x : k⸨X⸩) :
    ((laurentPsi k).character x : ℂ) = absoluteTraceAddCharThree k standardPsi0 (x.coeff 0) :=
  rfl

theorem laurentPsi_exp (x : k⸨X⸩) :
    ((laurentPsi k).character x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (absoluteTraceThree k (x.coeff 0)).val / 3) :=
  standardPsi0_apply _

theorem laurentPsi_teichmuller (z : k) :
    ((laurentPsi k).character (teichmuller k⸨X⸩ (laurentResidue k z) : k⸨X⸩) : ℂ) =
      absoluteTraceAddCharThree k standardPsi0 z := by
  rw [laurentPsi_apply, laurent_coeff_teichmuller]

/-- Multiplication by a monomial selects the opposite coefficient. -/
theorem laurentPsi_monomial_mul (x : k⸨X⸩) (d : ℤ) (a : k) :
    ((laurentPsi k).character (HahnSeries.single d a * x) : ℂ) =
      absoluteTraceAddCharThree k standardPsi0 (a * x.coeff (-d)) := by
  rw [laurentPsi_apply, HahnSeries.coeff_single_mul, zero_sub]

theorem laurentPsi_normalized : NormalizedPsi k⸨X⸩ (laurentPsi k) := by
  intro x
  rw [laurentPsi_apply, ← laurent_residue_coeff k x]
  letI := Fintype.ofFinite k
  letI := residueFieldFintype k⸨X⸩
  letI := ZMod.algebra k 3
  letI := ZMod.algebra (ResidueField k⸨X⸩) 3
  have hι : ∀ a : ZMod 3, laurentResidue k (algebraMap (ZMod 3) k a) =
      algebraMap (ZMod 3) (ResidueField k⸨X⸩) a := by
    have hhom : (laurentResidue k).toRingHom.comp (algebraMap (ZMod 3) k) =
        (algebraMap (ZMod 3) (ResidueField k⸨X⸩)) := RingHom.ext_zmod _ _
    exact fun a => DFunLike.congr_fun hhom a
  exact congrArg Units.val (absoluteTraceAddCharThreeUnits_map_of_ringEquiv k
    (laurentResidue k) hι standardPsi0 ((x : k⸨X⸩).coeff 0)).symm

theorem laurentPsi_base :
    basePsi k⸨X⸩ (laurentPsi k) (laurentPsi_conductor k) =
      absoluteTraceAddCharThree (ResidueField k⸨X⸩) standardPsi0 :=
  basePsi_eq_standard _ _ _ (laurentPsi_normalized k)

end

end GL3LLC.Fourier
