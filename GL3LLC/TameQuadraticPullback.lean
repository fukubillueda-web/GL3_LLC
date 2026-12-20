import GL3LLC.CubicNormAlgebra
import GL3LLC.BoundaryFieldPullback
import GL3LLC.StationaryCubicNormExpansion

/-!
# Quadratic logarithms under tame norm pullback

At the first layer beyond one third of the scaled Swan depth, all norm
terms of degree at least three disappear. Newton's identity converts
the remaining quadratic term into the trace of the quadratic logarithm.
This identifies the actual linearizer of the norm pullback.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.TameQuadraticPullback

open CubicNormalOverfield StationaryQuadraticConductor ArtinTraceCharacter
open scoped Classical CubicNormalOverfield

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (e : ℕ) (he : ramificationIndex F T = e) (hchar : residueCharacteristic F = 3)

omit [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] in
/-- The second coefficient identity in arbitrary degree, including degree one. -/
theorem second_coefficient (x : T) :
    2 * elementarySymmetric F T 2 x =
      Algebra.trace F T x ^ 2 - Algebra.trace F T (x^2) := by
  letI : Infinite F := Infinite.of_injective (fun n : ℤ => (exists_ord_eq F n).choose) (by
    intro m n h
    exact WithTop.coe_injective ((exists_ord_eq F m).choose_spec.symm.trans
      ((congrArg (ord F) h).trans (exists_ord_eq F n).choose_spec)))
  let L := overfield F T
  let s (y : T) := Finset.univ.val.map (fun σ : T →ₐ[F] L => σ y)
  have ht (y : T) : algebraMap F L (Algebra.trace F T y) = (s y).sum := by
    rw [← trace_apply, ← elementarySymmetric_one, TameHighNorm.coefficient_eq_esymm F T L]
    simp [s, Multiset.esymm, Multiset.powersetCard_one]
  have hsq : s (x^2) = (s x).map (fun y => y^2) := by
    simp [s, Multiset.map_map]
  apply (algebraMap F L).injective
  rw [map_mul, map_ofNat, TameHighNorm.coefficient_eq_esymm F T L, map_sub, map_pow,
    ht, ht, hsq]
  exact CubicNormAlgebra.two_mul_esymm_two (s x)

include he

/-- A coefficient of degree at least `k` is strictly deeper than `kd/3`. -/
private theorem coefficient_depth (d : ℕ) (x : T)
    (hx : x ∈ lattice T ((e*d/3+1 : ℕ) : ℤ)) (k i : ℕ) (hk : 0 < k) (hi : k ≤ i) :
    elementarySymmetric F T i x ∈ lattice F ((k*d/3+1 : ℕ) : ℤ) := by
  by_cases hle : i ≤ Module.finrank F T
  · have hepos : 0 < e := he ▸ ramificationIndex_pos F T
    apply lattice_antitone F _ (TameHighNorm.coefficient_bound F T e he x _ hx i hle)
    apply Int.ofNat_le.mpr
    rw [Nat.le_div_iff_mul_le hepos, add_mul, one_mul, mul_comm _ e]
    have h₁ := Nat.mul_le_mul_left e (Nat.mul_div_le (k*d) 3)
    have h₂ := Nat.mul_lt_mul_of_pos_left (show e*d < (e*d/3+1)*3 by omega) hk
    have h₃ := Nat.mul_le_mul_right (e*d/3+1) hi
    rw [mul_comm 3 (k*d/3), ← mul_assoc, mul_left_comm e k] at h₁
    rw [← mul_assoc k (e*d/3+1)] at h₂
    omega
  · rw [elementarySymmetric_of_finrank_lt F T (by omega)]
    exact zero_mem _

/-- Remove every term of degree at least three from the norm. -/
private theorem cubic_tail (d : ℕ) (x : T)
    (hx : x ∈ lattice T ((e*d/3+1 : ℕ) : ℤ)) :
    Algebra.norm F (1+x) - 1 - Algebra.trace F T x - elementarySymmetric F T 2 x ∈
      lattice F ((d+1 : ℕ) : ℤ) := by
  have hn : 1 ≤ Module.finrank F T := Module.finrank_pos
  rw [← norm_apply, ← trace_apply, norm_one_add_eq_one_add_sum_elementarySymmetric,
    add_sub_cancel_left, show Module.finrank F T = Module.finrank F T - 1 + 1 by omega,
    Finset.sum_range_succ', elementarySymmetric_one, add_sub_cancel_right]
  by_cases h : 2 ≤ Module.finrank F T
  · rw [show Module.finrank F T - 1 = Module.finrank F T - 2 + 1 by omega,
      Finset.sum_range_succ', add_sub_cancel_right, mem_lattice]
    apply ord_sum F
    intro i _
    have hc := coefficient_depth F T e he d x hx 3 (i+1+1+1) (by decide) (by omega)
    rw [show 3*d/3 = d by omega] at hc
    exact hc
  · rw [show Module.finrank F T - 1 = 0 by omega, Finset.sum_range_zero,
      elementarySymmetric_of_finrank_lt F T (by omega), sub_zero]
    exact zero_mem _

/-- Depth of the trace and of the nonlinear part of the norm. -/
theorem third_bounds (d : ℕ) (x : T) (hx : x ∈ lattice T ((e*d/3+1 : ℕ) : ℤ)) :
    Algebra.trace F T x ∈ lattice F ((d/3+1 : ℕ) : ℤ) ∧
    Algebra.norm F (1+x) - 1 - Algebra.trace F T x ∈ lattice F ((2*d/3+1 : ℕ) : ℤ) ∧
    Algebra.norm F (1+x) - 1 ∈ lattice F ((d/3+1 : ℕ) : ℤ) := by
  have ht := coefficient_depth F T e he d x hx 1 1 (by decide) le_rfl
  rw [one_mul, elementarySymmetric_one, trace_apply] at ht
  have hq := coefficient_depth F T e he d x hx 2 2 (by decide) le_rfl
  have htail := cubic_tail F T e he d x hx
  have hsum := add_mem_lattice F (lattice_antitone F (by omega) htail) hq
  rw [sub_add_cancel] at hsum
  refine ⟨ht,hsum,?_⟩
  simpa only [sub_add_cancel] using add_mem_lattice F (lattice_antitone F (by omega) hsum) ht

include hchar

/-- Truncated logarithm of the norm is the trace of the truncated logarithm
modulo the base conductor layer. -/
theorem log_norm (d : ℕ) (x : T) (hx : x ∈ lattice T ((e*d/3+1 : ℕ) : ℤ)) :
    let y := Algebra.norm F (1+x) - 1
    y - y^2/2 - Algebra.trace F T (x - x^2/2) ∈ lattice F ((d+1 : ℕ) : ℤ) := by
  have h₂ : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h₂' : (2:F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h₂])
  have hq : elementarySymmetric F T 2 x =
      (Algebra.trace F T x ^ 2 - Algebra.trace F T (x^2)) / 2 :=
    (eq_div_iff h₂').mpr ((mul_comm _ _).trans (second_coefficient F T x))
  obtain ⟨ht, hdiff, hy⟩ := third_bounds F T e he d x hx
  let y := Algebra.norm F (1+x) - 1
  have hs : (y - Algebra.trace F T x) * (y + Algebra.trace F T x) / 2 ∈
      lattice F ((d+1 : ℕ) : ℤ) := by
    rw [div_mem_lattice_iff F _ _ 0 _ h₂]
    exact lattice_antitone F (by omega) (mul_mem_lattice F hdiff (add_mem_lattice F hy ht))
  convert sub_mem_lattice F (cubic_tail F T e he d x hx) hs using 1
  dsimp only [y]
  rw [StationaryCubicNormExpansion.trace_quadratic, hq]
  ring

variable [IsTopologicalRing F] [IsModuleTopology F T]
  (ht : ¬ 3 ∣ Module.finrank F T) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ν : LocalQuasiCharData F) (μ : LocalQuasiCharData T) (hμ : μ.character = ν.character.compNorm)
  (c : F) (hc : CubicWeil.Linearizes F ψ ν c)

include hψ hc

/-- Pull back the quadratic linearization at the exact one-third depth,
without assuming the degree is prime to three. -/
theorem quadratic (u : Tˣ)
    (hu : u ∈ unitFiltration T (e*(ν.conductor-1)/3+1)) :
    ν.character.compNorm u = (traceAddCharData F T ψ).character
      (algebraMap F T c * ((u:T)-1-((u:T)-1)^2/2)) := by
  let d := ν.conductor-1
  let x := (u:T)-1
  have hx : x ∈ lattice T ((e*d/3+1 : ℕ) : ℤ) := unit_displacement_mem T (by omega) hu
  have hn : ((normUnits F T u : F)) = Algebra.norm F (1+x) := by
    rw [coe_normUnits, norm_apply, show 1+x = (u:T) by unfold x; rw [add_sub_cancel]]
  have hm : normUnits F T u ∈ unitFiltration F (d/3+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hn]
    exact (third_bounds F T e he d x hx).2.2
  have hcm : c ∈ lattice F (-(d:ℤ)) := by
    rcases hc.1 with ⟨_, rfl⟩ | ⟨_, ho⟩
    · exact zero_mem _
    · exact (mem_lattice F).mpr ho.ge
  change ν.character (normUnits F T u) =
    (traceAddCharData F T ψ).character (algebraMap F T c * (x-x^2/2))
  rw [hc.2.1 _ hm, hn, traceAddCharData_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
  let y := Algebra.norm F (1+x) - 1
  have hzero : ψ.character (c*(y-y^2/2 - Algebra.trace F T (x-x^2/2))) = 1 :=
    (ψ.trivialOnLattice_iff _).mpr (by omega) _
      (mul_mem_lattice F hcm (log_norm F T e he hchar d x hx))
  rw [mul_sub] at hzero
  have hcancel := ContinuousAddChar.map_add_eq_mul ψ.character
    (c*(y-y^2/2) - c*Algebra.trace F T (x-x^2/2)) (c*Algebra.trace F T (x-x^2/2))
  rwa [sub_add_cancel, hzero, one_mul] at hcancel

include ht hμ in
/-- Tame norm pullback scales the Swan conductor by `e`. Both prescriptions
use the embedded coefficient, also when the character has Swan zero. -/
theorem linearizes :
    μ.conductor - 1 = e*(ν.conductor - 1) ∧
    CubicWeil.Linearizes T (traceAddCharData F T ψ) μ (algebraMap F T c) := by
  have hsw := BoundaryFieldPullback.swan F T e he hchar ht ν μ hμ
  refine ⟨hsw, ?_⟩
  unfold CubicWeil.Linearizes
  rw [hsw, hμ]
  have hq := quadratic F T e he hchar ψ hψ ν c hc
  rcases hc.1 with ⟨hd, hz⟩ | ⟨hd, ho⟩
  · refine ⟨Or.inl ⟨by rw [hd, mul_zero], by rw [hz, map_zero]⟩, hq, ?_⟩
    simpa only [hd, mul_zero, Nat.zero_div, hz, map_zero, zero_mul] using hq
  · have hep : 0 < e := he ▸ ramificationIndex_pos F T
    have hco : ord T (algebraMap F T c) =
        ((-((e*(ν.conductor-1) : ℕ) : ℤ)) : WithTop ℤ) := by
      rw [ord_algebraMap, he, ho]
      change e • ((-((ν.conductor-1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) = _
      rw [← WithTop.coe_nsmul]
      simp
    refine ⟨Or.inr ⟨Nat.mul_pos hep hd, hco⟩, hq, ?_⟩
    let t := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [ho]; simp))
    exact TameHighNorm.linearization F T e he ψ ν (ν.conductor-1) (by omega) t
      (IwahoriDeterminantPhase.of_linearizes F ψ ν c hc)

end GL3LLC.TameQuadraticPullback
