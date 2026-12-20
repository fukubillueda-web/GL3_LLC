import GL3LLC.FourierSecondSpecialization
import Mathlib.NumberTheory.Padics.Complex

/-!
# Discrete coefficient reductions for the second determinant line

The strict 2-adic congruence subgroups separate the multiplicative
coefficients. Taking all the quotients together gives a Hausdorff
coefficient group. The continuous characters at the separate precisions
assemble into a character with values in this product, allowing direct
application of weighted specialization.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open AffineEtale
noncomputable section

namespace Geometry

variable (ι : ℂ ≃+* PadicAlgCl 2) (n : ℕ)

private theorem near_one_norm {z : PadicAlgCl 2} (hz : ‖z - 1‖ < (1/2 : ℝ)^n) :
    ‖z‖ = 1 := by
  have h : ‖z - 1‖ < 1 := hz.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  apply le_antisymm
  · have hu := (PadicAlgCl.isNonarchimedean 2) (z-1) 1
    rw [sub_add_cancel, norm_one, max_eq_right h.le] at hu
    exact hu
  have hl := (PadicAlgCl.isNonarchimedean 2) z (-(z-1))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_one, norm_neg, le_max_iff] at hl
  exact hl.resolve_right h.not_ge

/-- The congruence subgroup at strict radius 2⁻ⁿ in the coefficient field. -/
def congruence : Subgroup ℂˣ := by
  refine Subgroup.ofDiv {z | ‖ι (z:ℂ) - 1‖ < (1/2 : ℝ)^n} ⟨1,?_⟩ ?_
  · change ‖ι ((1 : ℂˣ):ℂ) - 1‖ < _
    rw [Units.val_one, map_one, sub_self, norm_zero]
    positivity
  intro x hx y hy
  change ‖ι (x:ℂ) - 1‖ < (1/2 : ℝ)^n at hx
  change ‖ι (y:ℂ) - 1‖ < (1/2 : ℝ)^n at hy
  change ‖ι ((x * y⁻¹ : ℂˣ) : ℂ) - 1‖ < (1/2 : ℝ)^n
  rw [← div_eq_mul_inv, Units.val_div_eq_div_val, map_div₀,
    div_sub_one ((map_ne_zero ι).mpr y.ne_zero), norm_div, near_one_norm n hy, div_one]
  have he := (PadicAlgCl.isNonarchimedean 2) (ι (x:ℂ) - 1) (-(ι (y:ℂ)-1))
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_right, norm_neg] at he
  exact he.trans_lt (max_lt hx hy)

theorem mem_congruence (z : ℂˣ) :
    z ∈ congruence ι n ↔ ‖ι (z:ℂ) - 1‖ < (1/2 : ℝ)^n := Iff.rfl

/-- The coefficient quotient with the discrete topology at each precision. -/
def ModGroup := ℂˣ ⧸ congruence ι n

instance : CommGroup (ModGroup ι n) := inferInstanceAs (CommGroup (ℂˣ ⧸ congruence ι n))
instance : TopologicalSpace (ModGroup ι n) := ⊥
instance : DiscreteTopology (ModGroup ι n) := ⟨rfl⟩

def reduce : ℂˣ →* ModGroup ι n := QuotientGroup.mk' (congruence ι n)

theorem reduce_one_iff (z : ℂˣ) :
    reduce ι n z = 1 ↔ ‖ι (z:ℂ) - 1‖ < (1/2 : ℝ)^n :=
  (QuotientGroup.eq_one_iff z).trans (mem_congruence ι n z)

theorem reduce_eq_iff (x y : ℂˣ) :
    reduce ι n x = reduce ι n y ↔ ‖ι (x:ℂ) / ι (y:ℂ) - 1‖ < (1/2 : ℝ)^n := by
  rw [← div_eq_one, ← map_div, reduce_one_iff, Units.val_div_eq_div_val, map_div₀]

theorem reduce_ext (x y : ℂˣ) (h : ∀ n, reduce ι n x = reduce ι n y) : x = y := by
  apply Units.ext
  apply ι.injective
  apply (div_eq_one_iff_eq ((map_ne_zero ι).mpr y.ne_zero)).mp
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne) (by norm_num : (1/2 : ℝ) < 1)
  exact hd.not_ge ((reduce_eq_iff ι d x y).mp (h d)).le

/-- A family continuous in the coefficient topology becomes locally
constant at every fixed precision. -/
theorem locallyConstant_reduce {X : Type*} [TopologicalSpace X] (f : X → ℂˣ)
    (hf : Continuous fun x => ι (f x : ℂ)) :
    IsLocallyConstant (fun x => reduce ι n (f x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y => ‖ι (f y : ℂ) / ι (f x : ℂ) - 1‖ :=
    ((hf.div_const _).sub continuous_const).norm
  simp only [reduce_eq_iff]
  apply hc.continuousAt.eventually_lt continuousAt_const
  rw [div_self ((map_ne_zero ι).mpr (f x).ne_zero), sub_self, norm_zero]
  positivity

theorem continuous_reduce {X : Type*} [TopologicalSpace X] (f : X → ℂˣ)
    (hf : Continuous fun x => ι (f x : ℂ)) :
    Continuous (fun x => reduce ι n (f x)) :=
  (locallyConstant_reduce ι n f hf).continuous

/-- The full system of reductions separates all the original coefficients. -/
def reductions : ℂˣ →* (∀ n, ModGroup ι n) := MonoidHom.pi (reduce ι)

theorem reductions_injective : Function.Injective (reductions ι) :=
  fun x y h => reduce_ext ι x y (congrFun h)

theorem reductions_line {k : Type} [Field k] (v : Values k ℂˣ)
    (h : ∀ n, WeilLine (k := k) (fun K _ _ _ y => reduce ι n (v K y))) :
    WeilLine (k := k) (fun K _ _ _ y => reductions ι (v K y)) := by
  choose a χ hχ using h
  let ψ : Character (genericPoint k[X]) (∀ n, ModGroup ι n) :=
    ⟨MonoidHom.pi (fun n => (χ n).val), continuous_pi fun n => (χ n).property⟩
  refine ⟨a, ψ, ?_⟩
  intro K _ _ _ y
  funext n
  rw [Pi.mul_apply, Pi.pow_apply]
  exact hχ n K y

end Geometry

namespace Deformation

open Geometry RankThree GodementJacquet CompactInducedLine Section17Supercuspidal

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- Simultaneous specialization in the product of the discrete coefficient
groups recovers the exact determinant and all twisted local constants. -/
theorem match_of_reductions (D : Deformation k) (ι : ℂ ≃+* PadicAlgCl 2)
    (hs : ∀ (ν : ContinuousQuasiChar k⸨X⸩) (n : ℕ),
      WeilLine (k := k) (fun K _ _ _ y => reduce ι n (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ)
    (hπ : IsSupercuspidal (rep I χ)) :
    D.initial.det = D.line (origin k) ∧ Match (laurentPsi k) (model I χ hπ).cls D.initial.cls :=
  D.match_of_second_line (reductions ι) (reductions_injective ι)
    (fun ν => reductions_line ι (D.secondValue ν) (hs ν)) I χ ha hπ

end Deformation
end
end GL3LLC.Fourier
