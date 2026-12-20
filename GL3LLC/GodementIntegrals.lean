import GL3LLC.ClassicalGodementJacquet
import GL3LLC.IwahoriSupport
import GL3LLC.IwahoriCosetIntegral
import GL3LLC.IwahoriVolume

/-!
# Evaluation of the two Godement–Jacquet integrals

The first integral is the multiplicative volume of the test layer.
The dual integral reduces to a finite sum on the larger unit group.
The character law on the test layer is all that is needed for each
summand to be constant on a coset. Both determinant shells are verified
before applying the functional equation.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GodementJacquet

open Section17IwahoriPowers IwahoriUnits IwahoriCosetIntegral
open Section17Supercuspidal Section17ClassicalDepth AutomorphicVolumePower EpsilonPower
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Left action of the linear character on a normalized coefficient. -/
def LinearPhase (ψ : LocalAddCharData F) (b : Group3 F) (N : ℤ) (hn : 0 < N)
    (f : Group3 F → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ u ∈ U F N hn, ∀ g,
    f (u * g) = (ψ.character (b.val * (u.val - 1)).trace : ℂ) * f g

def summand (ψ : LocalAddCharData F) (b : Group3 F) (f : Group3 F → ℂ)
    (y : Group3 F) : ℂ :=
  (ψ.character (b*y).val.trace : ℂ) * f (b*y)⁻¹

section Integrals

variable [MeasurableSpace (Group3 F)] [BorelSpace (Group3 F)]
  (ψ : LocalAddCharData F) (dg : Measure (Group3 F)) [dg.IsHaarMeasure]

theorem primal (N : ℤ) (hn : 0 < N) (b : Group3 F)
    (f : Group3 F → ℂ) (hf : LinearPhase F ψ b N hn f) :
    let Z := fun g : Group3 F => test F ψ N 1 b.val g.val * f g
    OnShell F Z 0 ∧ Integrable Z dg ∧
      (∫ g, Z g ∂dg) = (dg.real (U F N hn : Set (Group3 F)) : ℂ) := by
  let Z := fun g : Group3 F => test F ψ N 1 b.val g.val * f g
  have hs (g) (hg : Z g ≠ 0) : g ∈ U F N hn := by
    rw [mem_U]
    by_contra h
    exact hg (by simp [Z, test, h])
  have hv (g : Group3 F) (hg : g ∈ U F N hn) : Z (1 * g) = 1 := by
    have he := hf.2 g hg 1
    rw [mul_one, hf.1, mul_one] at he
    rw [one_mul]
    unfold Z
    rw [test, if_pos ((mem_U F N hn g).mp hg), he, Matrix.trace_mul_comm,
      ← Units.val_mul, ← ContinuousAddChar.map_add_eq_mul, neg_add_cancel]
    exact congrArg Units.val ψ.character.toAddChar.map_zero_eq_one
  obtain ⟨hi, he⟩ := integral_coset F dg N hn 1 1 Z hv
    (fun g hg => by simpa only [inv_one, one_mul] using hs g hg)
  refine ⟨fun g hg => ?_, hi, (he.trans (mul_one _))⟩
  simpa using ord_det_unit F N hn g (hs g hg)

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]
  (hψ : ψ.conductor = -1) (μ : Measure (Mat F)) [μ.IsAddHaarMeasure]

include hψ in
theorem dual {ι : Type} [Fintype ι]
    (S N R : ℤ) (he : R = S + 1 - N) (hr : 0 < R) (hn : 0 < N) (hle : R ≤ N)
    (b : Group3 F) (hb : InIwahoriPower F (-S) b.val)
    (hi : InIwahoriPower F S (b⁻¹).val) (hd : ord F b.val.det = ((-S : ℤ) : WithTop ℤ))
    (f : Group3 F → ℂ) (hf : LinearPhase F ψ b N hn f)
    (y : ι → Group3 F) (hy : ∀ i, y i ∈ U F R hr)
    (hsep : ∀ i j, (y i)⁻¹ * y j ∈ U F N hn → i = j)
    (hcover : ∀ g ∈ U F R hr, f (b*g)⁻¹ ≠ 0 → ∃ i, (y i)⁻¹ * g ∈ U F N hn) :
    let Z := fun g : Group3 F => fourier F ψ μ (test F ψ N 1 b.val) g.val * f g⁻¹
    OnShell F Z S ∧ Integrable Z dg ∧
      (∫ g, Z g ∂dg) = (dg.real (U F N hn : Set (Group3 F)) : ℂ) *
        ((μ.real (layer F N) : ℂ) * ∑ i, summand F ψ b f (y i)) := by
  let Z := fun g : Group3 F => fourier F ψ μ (test F ψ N 1 b.val) g.val * f g⁻¹
  have hfour (g : Group3 F) : Z g =
      (if b⁻¹ * g ∈ U F R hr then
        (μ.real (layer F N) : ℂ) * (ψ.character g.val.trace : ℂ) else 0) * f g⁻¹ := by
    unfold Z
    rw [fourier_test F ψ hψ μ, one_mul, support_iff F S N R he hr b hb hi]
  have hs (g) (hg : Z g ≠ 0) : b⁻¹ * g ∈ U F R hr := by
    by_contra h
    exact hg (by rw [hfour, if_neg h, zero_mul])
  have hsh : OnShell F Z S := by
    intro g hg
    simpa only [mul_inv_cancel_left] using
      (ord_det_translate F R hr b (b⁻¹ * g) (hs g hg)).trans hd
  let d (i : ι) := (μ.real (layer F N) : ℂ) * summand F ψ b f (y i)
  have hv (i : ι) (u : Group3 F) (hu : u ∈ U F N hn) :
      Z (b * y i * u) = d i := by
    have hu' := U_antitone F hr hn hle hu
    have hm : b⁻¹ * (b * y i * u) ∈ U F R hr := by
      rw [← mul_assoc b⁻¹, inv_mul_cancel_left]
      exact (U F R hr).mul_mem (hy i) hu'
    have hp := hf.2 u hu (b * y i * u)⁻¹
    rw [mul_inv_rev, mul_inv_cancel_left] at hp
    rw [hfour, if_pos hm, trace_translate F ψ hψ S N R he hr hn b hb _ _ (hy i) hu,
      Units.val_mul]
    unfold d summand
    simp only [mul_inv_rev, mul_assoc] at hp ⊢
    rw [← hp]
  have hc (g) (hg : Z g ≠ 0) : ∃ i, (b * y i)⁻¹ * g ∈ U F N hn := by
    obtain ⟨i, h⟩ := hcover (b⁻¹ * g) (hs g hg) (by
      rw [mul_inv_cancel_left]
      exact right_ne_zero_of_mul hg)
    exact ⟨i, by rwa [mul_inv_rev, mul_assoc]⟩
  have hsep' (i j : ι) (h : (b * y i)⁻¹ * (b * y j) ∈ U F N hn) : i = j := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
    exact hsep i j h
  obtain ⟨hint, hint'⟩ := integral_cosets F dg N hn (fun i => b * y i) d Z hsep' hv hc
  refine ⟨hsh, hint, ?_⟩
  rw [hint']
  simp only [d, ← Finset.mul_sum]

end Integrals

end
end GL3LLC.GodementJacquet
