import GL3LLC.IwahoriTopology
import GL3LLC.IwahoriDigits
import GL3LLC.AutomorphicVolumePower
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Additive volumes of Iwahori layers

The diagonal digits partition each integer layer into `q³` translates
of the next one. The product of the volumes of layers zero and one fixes
the normalization of the resulting geometric progression.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriVolume

open Section17IwahoriPowers IwahoriDigits CubicIwahoriBasis IwahoriTopology
open AutomorphicVolumePower
open scoped Function

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- A translate of the next layer by one diagonal residue representative. -/
def digitSet (r : ℤ) (t : E) (x : Fin 3 → ResidueField F) :
    Set (Matrix (Fin 3) (Fin 3) F) :=
  {X | InIwahoriPower F (r + 1) (X - emb F E hdeg hres pi hpi t * diag F x)}

theorem isOpen_digitSet (r : ℤ) (t : E) (x : Fin 3 → ResidueField F) :
    IsOpen (digitSet F E hdeg hres pi hpi r t x) :=
  (isOpen_layer F (r + 1)).preimage
    (continuous_id.sub (continuous_const (y := emb F E hdeg hres pi hpi t * diag F x)))

/-- Any field element of order `r` gives a disjoint decomposition of layer
`r` by translates of layer `r + 1`. -/
theorem digit_partition (r : ℤ) (t : E) (ht : ord E t = (r : WithTop ℤ)) :
    {X | InIwahoriPower F r X} = ⋃ x, digitSet F E hdeg hres pi hpi r t x ∧
    Pairwise (Disjoint on digitSet F E hdeg hres pi hpi r t) := by
  have hmem (x : Fin 3 → ResidueField F) (X : Matrix (Fin 3) (Fin 3) F)
      (hX : X ∈ digitSet F E hdeg hres pi hpi r t x) : InIwahoriPower F r X := by
    have h := IwahoriUnits.add_mem F (inIwahoriPower_antitone F
      (show r ≤ r + 1 by omega) hX) (emb_digit_mem F E hdeg hres pi hpi t ht x)
    simpa only [sub_add_cancel] using h
  constructor
  · ext X
    rw [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun hX => (exists_unique_emb_digit F E hdeg hres pi hpi t ht X hX).exists,
      fun ⟨x, hx⟩ => hmem x X hx⟩
  · intro x y hxy
    apply Set.disjoint_left.mpr
    intro X hx hy
    exact hxy ((exists_unique_emb_digit F E hdeg hres pi hpi t ht X
      (hmem x X hx)).unique hx hy)

variable
  [MeasurableSpace (Matrix (Fin 3) (Fin 3) F)] [BorelSpace (Matrix (Fin 3) (Fin 3) F)]
  (μ : Measure (Matrix (Fin 3) (Fin 3) F)) [μ.IsAddHaarMeasure]

theorem measure_digitSet (r : ℤ) (t : E) (x : Fin 3 → ResidueField F) :
    μ (digitSet F E hdeg hres pi hpi r t x) = μ {X | InIwahoriPower F (r + 1) X} := by
  unfold digitSet
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right μ (-(emb F E hdeg hres pi hpi t * diag F x))
    {X | InIwahoriPower F (r + 1) X}

include hdeg hres hpi

/-- Consecutive volumes have ratio `q³`, for positive and negative layers. -/
theorem volume_step (r : ℤ) :
    μ.real {X | InIwahoriPower F (r + 1) X} * (residueCard F : ℝ) ^ 3 =
      μ.real {X | InIwahoriPower F r X} := by
  letI := residueFieldFintype F
  let t := (pi : E) ^ r
  obtain ⟨hU, hd⟩ := digit_partition F E hdeg hres pi hpi r t (ord_uniformizer_zpow E hpi r)
  have hm (x : Fin 3 → ResidueField F) :
      MeasurableSet (digitSet F E hdeg hres pi hpi r t x) :=
    (isOpen_digitSet F E hdeg hres pi hpi r t x).measurableSet
  have hf (x : Fin 3 → ResidueField F) : μ (digitSet F E hdeg hres pi hpi r t x) ≠ ⊤ := by
    rw [measure_digitSet]
    exact (isCompact_layer F (r + 1)).measure_ne_top
  rw [hU, measureReal_iUnion_fintype hd hm hf]
  simp only [measureReal_def, measure_digitSet, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  exact mul_comm _ _

/-- Under self-dual normalization the actual volume of the layer of
index `r` is `q^(3/2 - 3r)`. -/
theorem volume
    (hdual : (μ.real {X | InIwahoriPower F 0 X} : ℂ) *
      (μ.real {X | InIwahoriPower F 1 X} : ℂ) = 1) (r : ℤ) :
    (μ.real {X | InIwahoriPower F r X} : ℂ) = AutomorphicVolumePower.vol F r := by
  let m (i : ℤ) := μ.real {X | InIwahoriPower F i X}
  have hstep (i : ℤ) : (m (i + 1) : ℂ) * (residueCard F : ℂ) ^ 3 = m i := by
    exact_mod_cast volume_step F E hdeg hres pi hpi μ i
  have hne : (residueCard F : ℂ) ^ 3 ≠ 0 := by
    letI := residueFieldFintype F
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ResidueField F)))
  change (m r : ℂ) = vol F r
  induction r using Int.induction_on with
  | zero =>
    have hd : m 0 * m 1 = 1 := by exact_mod_cast hdual
    have hs : m 1 * (residueCard F : ℝ) ^ 3 = m 0 := by
      simpa only [zero_add] using volume_step F E hdeg hres pi hpi μ 0
    rw [vol_zero, ← Complex.ofReal_pow]
    apply congrArg Complex.ofReal
    apply (sq_eq_sq₀ measureReal_nonneg (by positivity)).mp
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), sq]
    calc
      m 0 * m 0 = m 0 * (m 1 * (residueCard F : ℝ) ^ 3) := congrArg (m 0 * ·) hs.symm
      _ = _ := by rw [← mul_assoc, hd, one_mul]
  | succ i ih =>
    apply mul_right_cancel₀ hne
    rw [hstep, vol_succ, ih]
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    have hv := vol_succ F (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [sub_add_cancel] at hv
    exact h.symm.trans hv

end GL3LLC.IwahoriVolume
