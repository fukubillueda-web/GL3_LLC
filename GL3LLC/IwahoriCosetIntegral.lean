import GL3LLC.IwahoriTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration on finite unions of Iwahori cosets

For the stationary terms in thm:general-automorphic-factors, the integrand
is constant on each of finitely many disjoint left translates of a compact
open subgroup. Their common Haar volume factors out of the integral.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriCosetIntegral

open IwahoriUnits IwahoriTopology

local notation "GL₃" => Matrix.GeneralLinearGroup (Fin 3)

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace (GL₃ F)] [BorelSpace (GL₃ F)]
  (dg : Measure (GL₃ F)) [dg.IsHaarMeasure] (r : ℤ) (hr : 0 < r)

omit [BorelSpace (GL₃ F)] in
theorem measureReal_U_ne_zero : dg.real (U F r hr : Set (GL₃ F)) ≠ 0 := by
  rw [Measure.real_def, ENNReal.toReal_ne_zero]
  exact ⟨((isOpen_U F r hr).measure_pos dg ⟨1, (U F r hr).one_mem⟩).ne',
    (isCompact_U F r hr).measure_lt_top.ne⟩

/-- Constancy on the cosets and vanishing elsewhere imply both integrability
and the finite sum formula, without a separate measurability hypothesis on f. -/
theorem integral_cosets {ι : Type*} [Fintype ι] (a : ι → GL₃ F) (c : ι → ℂ) (f : GL₃ F → ℂ)
    (hdisj : ∀ i j, (a i)⁻¹ * a j ∈ U F r hr → i = j)
    (hval : ∀ i g, g ∈ U F r hr → f (a i * g) = c i)
    (hsupp : ∀ g, f g ≠ 0 → ∃ i, (a i)⁻¹ * g ∈ U F r hr) :
    Integrable f dg ∧
      (∫ g, f g ∂dg) = (dg.real (U F r hr : Set (GL₃ F)) : ℂ) * ∑ i, c i := by
  let S (i : ι) := (fun g => (a i)⁻¹ * g) ⁻¹' (U F r hr : Set (GL₃ F))
  let v (i : ι) := (S i).indicator (fun _ => c i)
  have hS (i : ι) : MeasurableSet (S i) :=
    (isOpen_U F r hr).measurableSet.preimage (measurable_const_mul _)
  have hμ (i : ι) : dg (S i) = dg (U F r hr : Set (GL₃ F)) :=
    measure_preimage_mul dg _ _
  have hint (i : ι) : Integrable (v i) dg := by
    apply (integrable_indicator_iff (hS i)).mpr
    exact integrableOn_const (by rw [hμ]; exact (isCompact_U F r hr).measure_lt_top.ne)
  have he : f = fun g => ∑ i, v i g := by
    funext g
    by_cases hg : ∃ i, g ∈ S i
    · obtain ⟨i, hi⟩ := hg
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · unfold v
        rw [Set.indicator_of_mem hi]
        simpa only [mul_inv_cancel_left] using hval i ((a i)⁻¹ * g) hi
      · intro j _ hji
        apply Set.indicator_of_notMem
        intro hj
        apply hji
        apply hdisj
        have h := (U F r hr).mul_mem (show (a j)⁻¹ * g ∈ U F r hr from hj)
          ((U F r hr).inv_mem (show (a i)⁻¹ * g ∈ U F r hr from hi))
        simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h
    · have hz : f g = 0 := by_contra fun hn => hg (hsupp g hn)
      rw [hz]
      exact (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem
        (show g ∉ S i from fun hi => hg ⟨i, hi⟩) _).symm
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold v
  rw [integral_indicator (hS i), setIntegral_const, Complex.real_smul,
    Measure.real_def, hμ, Measure.real_def]

/-- The one-coset case allows an arbitrary left translate. -/
theorem integral_coset (a : GL₃ F) (c : ℂ) (f : GL₃ F → ℂ)
    (hval : ∀ g, g ∈ U F r hr → f (a * g) = c)
    (hsupp : ∀ g, f g ≠ 0 → a⁻¹ * g ∈ U F r hr) :
    Integrable f dg ∧
      (∫ g, f g ∂dg) = (dg.real (U F r hr : Set (GL₃ F)) : ℂ) * c := by
  simpa using integral_cosets F dg r hr (fun _ : Unit => a) (fun _ => c) f
    (fun i j _ => Subsingleton.elim i j) (fun _ => hval) (fun g hg => ⟨(), hsupp g hg⟩)

end GL3LLC.IwahoriCosetIntegral
