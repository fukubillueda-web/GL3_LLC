import GL3LLC.IwahoriTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The Fourier transform of a translated Iwahori layer

We use the positive trace pairing and an arbitrary additive Haar measure.
The computation uses translation invariance, including for the vanishing
off the dual layer. Fourier inversion at zero gives the product of the
volumes of two dual layers for the self-dual measure.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GodementJacquet

open Section17IwahoriPowers IwahoriUnits IwahoriTraceDual IwahoriTopology
open scoped Classical

noncomputable section

abbrev Mat (F : Type) := Matrix (Fin 3) (Fin 3) F
abbrev Group3 (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin 3) F

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]


def layer (r : ℤ) : Set (Mat F) := {X | InIwahoriPower F r X}

def Schwartz (f : Mat F → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∃ K : Set (Mat F), IsCompact K ∧ ∀ X ∉ K, f X = 0

def test (ψ : LocalAddCharData F) (r : ℤ) (a B X : Mat F) : ℂ :=
  if InIwahoriPower F r (X - a) then
    (ψ.character (-((X - a) * B).trace) : ℂ) else 0

theorem add_layer_iff (r : ℤ) (X Z : Mat F) (hZ : InIwahoriPower F r Z) :
    InIwahoriPower F r (X + Z) ↔ InIwahoriPower F r X := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using IwahoriUnits.sub_mem F h hZ
  · exact fun h => IwahoriUnits.add_mem F h hZ

theorem test_schwartz (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : ℤ) (a B : Mat F) : Schwartz F (test F ψ r a B) := by
  constructor
  · obtain ⟨n, hn⟩ := exists_layer F B
    let s := max r ((n : ℤ) + 1)
    rw [IsLocallyConstant.iff_exists_open]
    intro X
    refine ⟨(fun Y : Mat F => Y - X) ⁻¹' layer F s,
      (isOpen_layer F s).preimage (continuous_id.sub continuous_const), ?_, ?_⟩
    · change InIwahoriPower F s (X - X)
      simp [InIwahoriPower]
    · intro Y hY
      change InIwahoriPower F s (Y - X) at hY
      have hZ := inIwahoriPower_antitone F (show r ≤ s from le_max_left _ _) hY
      have hb := (trace_dual F ψ hψ s B).mpr
        (inIwahoriPower_antitone F (by unfold s; omega) hn) (Y-X) hY
      have he : Y - a = (X - a) + (Y - X) := by abel
      rw [test, test, he, add_layer_iff F r _ _ hZ, add_mul, Matrix.trace_add, neg_add,
        ContinuousAddChar.map_add_eq_mul]
      have hneg : ψ.character (-((Y - X) * B).trace) = 1 :=
        (AddChar.map_neg_eq_inv ψ.character.toAddChar _).trans (inv_eq_one.mpr hb)
      rw [hneg, mul_one]
  · refine ⟨(fun Y : Mat F => Y + a) '' layer F r,
      (isCompact_layer F r).image (continuous_id.add continuous_const), ?_⟩
    intro X hX
    exact if_neg fun h => hX ⟨X-a, h, sub_add_cancel _ _⟩

variable [MeasurableSpace (Mat F)] [BorelSpace (Mat F)]

def fourier (ψ : LocalAddCharData F) (μ : Measure (Mat F)) (f : Mat F → ℂ)
    (Y : Mat F) : ℂ :=
  ∫ X, f X * (ψ.character (X * Y).trace : ℂ) ∂μ

/-- Fourier inversion at the origin. -/
def SelfDual (ψ : LocalAddCharData F) (μ : Measure (Mat F)) : Prop :=
  ∀ f, Schwartz F f → (∫ Y, fourier F ψ μ f Y ∂μ) = f 0

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (μ : Measure (Mat F)) [μ.IsAddHaarMeasure]

include hψ in
theorem orthogonality (r : ℤ) (Y : Mat F) :
    (∫ X, if InIwahoriPower F r X then (ψ.character (X * Y).trace : ℂ) else 0 ∂μ) =
      if InIwahoriPower F (1-r) Y then (μ.real (layer F r) : ℂ) else 0 := by
  by_cases hY : InIwahoriPower F (1-r) Y
  · rw [if_pos hY]
    have he (X : Mat F) :
        (if InIwahoriPower F r X then (ψ.character (X * Y).trace : ℂ) else 0) =
        (layer F r).indicator (fun _ => (1 : ℂ)) X := by
      rw [Set.indicator]
      by_cases hx : InIwahoriPower F r X
      · rw [if_pos hx, if_pos (show X ∈ layer F r from hx),
          (trace_dual F ψ hψ r Y).mpr hY X hx, Units.val_one]
      · rw [if_neg hx, if_neg (show X ∉ layer F r from hx)]
    simp_rw [he]
    rw [integral_indicator_const 1 (show MeasurableSet (layer F r) from
      (isOpen_layer F r).measurableSet), Complex.real_smul, mul_one]
  · rw [if_neg hY]
    rw [← trace_dual F ψ hψ] at hY
    push Not at hY
    obtain ⟨Z, hZ, hn⟩ := hY
    let f := fun X : Mat F =>
      if InIwahoriPower F r X then (ψ.character (X * Y).trace : ℂ) else 0
    let c : ℂ := ψ.character (Z * Y).trace
    have hc : c ≠ 1 := fun eq => hn (Units.ext eq)
    have ht (X : Mat F) : f (Z + X) = c * f X := by
      unfold f c
      rw [add_mul, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul, Units.val_mul,
        add_comm Z X, add_layer_iff F r X Z hZ]
      split <;> simp
    have he := integral_add_left_eq_self (μ := μ) f Z
    simp_rw [ht] at he
    rw [integral_const_mul] at he
    by_contra h
    exact hc ((mul_eq_right₀ h).mp he)

include hψ in
theorem fourier_test (r : ℤ) (a B Y : Mat F) :
    fourier F ψ μ (test F ψ r a B) Y =
      if InIwahoriPower F (1-r) (Y-B) then
        (μ.real (layer F r) : ℂ) * (ψ.character (a * Y).trace : ℂ) else 0 := by
  rw [fourier, ← integral_add_left_eq_self _ a]
  have he (X : Mat F) : test F ψ r a B (a + X) * (ψ.character ((a + X) * Y).trace : ℂ) =
      (ψ.character (a * Y).trace : ℂ) *
        (if InIwahoriPower F r X then (ψ.character (X * (Y - B)).trace : ℂ) else 0) := by
    rw [test, add_sub_cancel_left]
    split
    · rw [← Units.val_mul, ← Units.val_mul, ← ContinuousAddChar.map_add_eq_mul,
        ← ContinuousAddChar.map_add_eq_mul, add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub]
      congr 2
      abel
    · rw [zero_mul, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, orthogonality F ψ hψ μ]
  split <;> simp [mul_comm]

include hψ in
theorem dual_volume (hd : SelfDual F ψ μ) (r : ℤ) :
    (μ.real (layer F r) : ℂ) * (μ.real (layer F (1-r)) : ℂ) = 1 := by
  have he := hd _ (test_schwartz F ψ hψ r 0 0)
  have hzero : ψ.character 0 = 1 := ψ.character.toAddChar.map_zero_eq_one
  have ht (Y : Mat F) :
      fourier F ψ μ (test F ψ r 0 0) Y =
        (layer F (1-r)).indicator (fun _ => (μ.real (layer F r) : ℂ)) Y := by
    rw [fourier_test F ψ hψ μ]
    simp only [sub_zero, zero_mul, Matrix.trace_zero, hzero, Units.val_one, mul_one]
    rfl
  simp_rw [ht] at he
  rw [integral_indicator_const _ (show MeasurableSet (layer F (1-r)) from
    (isOpen_layer F _).measurableSet), Complex.real_smul, mul_comm] at he
  simpa [test, InIwahoriPower, hzero] using he

end
end GL3LLC.GodementJacquet
