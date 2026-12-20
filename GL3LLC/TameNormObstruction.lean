import GL3LLC.TameHighNorm
import GL3LLC.TameLoweringLayer

/-!
# A norm obstruction on the last principal-unit layer

When the ramification index does not divide the depth, scalar extension
of the norm maps that layer into the next one. Hence a character trivial
on the principal norm kernel takes values of order dividing both the
degree and the residue characteristic there.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

section Principal

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The positive graded pieces of the unit filtration are killed by
the residue characteristic. -/
theorem principal_layer_pow (m : ℕ) (hm : 0 < m) (u : Eˣ) (hu : u ∈ unitFiltration E m) :
    u ^ residueCharacteristic E ∈ unitFiltration E (m+1) := by
  let p := residueCharacteristic E
  have hunit := (mem_unitGroup_iff_ord_eq_zero E u).mp (unitFiltration_le_unitGroup E m hu)
  let z : ringOfIntegers E := ⟨(u : E),(ord_nonneg_iff_mem_integer E _).mp hunit.ge⟩
  have hz : residueMap E z = 1 := by
    rw [← map_one (residueMap E), residueMap_eq_residueMap_iff]
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice E 0 u).mp
      (unitFiltration_antitone E hm hu)
  let s := ∑ j ∈ Finset.range p, z ^ j
  have hs : (s : E) ∈ lattice E 1 := by
    apply (residueMap_eq_zero_iff E s).mp
    simp [s,map_sum,hz]
  have he : (s : E) * ((u:E)-1) = (u:E)^p - 1 := by
    have h := congrArg (ringOfIntegers E).subtype (geom_sum_mul z p)
    rw [map_mul,map_sub,map_one,map_sub,map_pow] at h
    exact h
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_pow_eq_pow_val, ← he,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact mul_mem_lattice E hs (StationaryQuadraticConductor.unit_displacement_mem E hm hu)

end Principal

variable (K E : Type) [Field K] [Field E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [Algebra.IsSeparable K E]

local notation "e" => ramificationIndex K E
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K E))

/-- When the ramification index does not divide the depth, the norm
followed by scalar extension gains at least one unit layer. -/
theorem scalar_norm_deeper (m : ℕ) (hm : 0 < m) (he : ¬ e ∣ m)
    (u : Eˣ) (hu : u ∈ unitFiltration E m) :
    ι (normUnits K E u) ∈ unitFiltration E (m+1) := by
  have hpos := ramificationIndex_pos K E
  have hx := StationaryQuadraticConductor.unit_displacement_mem E hm hu
  have hN : normUnits K E u ∈ unitFiltration K (m/e+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, coe_normUnits,
      ← add_sub_cancel 1 (u : E), norm_one_add_eq_one_add_sum_elementarySymmetric,
      add_sub_cancel_left, mem_lattice]
    apply ord_sum K
    intro i hi
    rw [Finset.mem_range] at hi
    refine (WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr ?_)).trans ((mem_lattice K).mp
      (TameHighNorm.coefficient_bound K E e rfl _ m hx (i+1) hi))
    rw [Nat.le_div_iff_mul_le hpos, add_mul, one_mul, mul_comm _ e]
    have hlt := Nat.mul_div_lt_iff_not_dvd.mpr he
    have hle : m ≤ (i+1)*m := Nat.le_mul_of_pos_left m (Nat.succ_pos i)
    omega
  exact unitFiltration_antitone E (Nat.lt_mul_div_succ m hpos)
    ((TameLoweringLayer.scalar_mem K E (m/e+1) (Nat.succ_pos _) _).mpr hN)

/-- Triviality on the principal norm kernel forces the positive Swan
conductor to be a multiple of the ramification index. -/
theorem ramification_dvd_swan
    (htame : ¬residueCharacteristic E ∣ Module.finrank K E)
    (χ : ContinuousQuasiChar E) (m : ℕ) (hm : 0 < m)
    (hc : (canonicalLocalQuasiCharData E χ).conductor = m+1)
    (hker : ∀ u ∈ unitFiltration E 1, normUnits K E u = 1 → χ u = 1) :
    e ∣ m := by
  by_contra he
  have hχ : IsMultiplicativeConductor E χ (m+1) := by
    rw [← hc]
    exact (canonicalLocalQuasiCharData E χ).isConductor
  apply hχ.not_trivialOnPredecessor
  intro u hu
  let d := Module.finrank K E
  let v := ι (normUnits K E u)
  have hv : v ∈ unitFiltration E (m+1) := scalar_norm_deeper K E m hm he u hu
  have hvN : normUnits K E v = (normUnits K E u)^d := by
    apply Units.ext
    rw [coe_normUnits,norm_apply,Units.val_pow_eq_pow_val]
    exact Algebra.norm_algebraMap (R:=K) (S:=E) (normUnits K E u : K)
  have hz : χ (u^d/v) = 1 := by
    apply hker
    · exact (unitFiltration E 1).div_mem
        ((unitFiltration E 1).pow_mem (unitFiltration_antitone E hm hu) _)
        (unitFiltration_antitone E (Nat.succ_pos _) hv)
    rw [map_div,map_pow,hvN,div_eq_one]
  rw [map_div,map_pow,hχ.trivial v hv,div_one] at hz
  have hp : χ u ^ residueCharacteristic E = 1 := by
    rw [← map_pow]
    exact hχ.trivial _ (principal_layer_pow E m hm u hu)
  have hg := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hz)
  rw [show (residueCharacteristic E).gcd d = 1 from
    (residueCharacteristic_prime E).coprime_iff_not_dvd.mpr htame] at hg
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hg)

/-- A character of positive Swan conductor prime to the degree of a
totally ramified tame extension cannot factor through its norm on
principal units unless that extension is trivial. -/
theorem norm_obstruction (hres : residueDegree K E = 1)
    (htame : ¬residueCharacteristic E ∣ Module.finrank K E)
    (χ : ContinuousQuasiChar E) (m : ℕ) (hm : 0 < m)
    (hc : (canonicalLocalQuasiCharData E χ).conductor = m+1)
    (hcop : (Module.finrank K E).Coprime m)
    (hker : ∀ u ∈ unitFiltration E 1, normUnits K E u = 1 → χ u = 1) :
    Module.finrank K E = 1 := by
  apply hcop.eq_one_of_dvd
  rw [finrank_eq_ramificationIndex_mul_residueDegree K E,hres,mul_one]
  exact ramification_dvd_swan K E htame χ m hm hc hker

end GL3LLC.Fourier
