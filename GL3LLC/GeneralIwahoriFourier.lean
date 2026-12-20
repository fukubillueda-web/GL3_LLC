import GL3LLC.GeneralIwahoriPowers
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Basic

/-!
# Fourier transforms and matrix coefficients for the Iwahori filtration

For GLₙ, the Fourier transform of a phase on a translated Iwahori layer
is supported on a translate of its trace annihilator. A compact subgroup
average produces a smooth dual vector with the prescribed transformation
law for any occurring eigenline.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GeneralIwahori

open scoped Classical

noncomputable section

abbrev Mat (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev GroupN (F : Type) [Field F] (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) F

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

section Topology

/-- Fractional ideals are compact closed balls for the valuation. -/
theorem isCompact_lattice (r : ℤ) : IsCompact (lattice F r : Set F) := by
  obtain ⟨a, ha⟩ := exists_ord_eq F r
  have heq : (lattice F r : Set F) =
      {x : F | ValuativeRel.valuation F x ≤ ValuativeRel.valuation F a} := by
    ext x
    rw [SetLike.mem_coe, mem_lattice, ← ha, ord_le_ord_iff,
      Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F)]
    rfl
  rw [heq]
  exact IsNonarchimedeanLocalField.isCompact_closedBall F _

theorem isCompact_layer (r : ℤ) :
    IsCompact {X : Mat F n | InIwahoriPower F n r X} :=
  isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
    isCompact_lattice F (entryDepth r i j)

theorem isOpen_layer (r : ℤ) :
    IsOpen {X : Mat F n | InIwahoriPower F n r X} := by
  simp only [InIwahoriPower, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (lattice_isOpen F _).preimage (continuous_id.matrix_elem i j)

/-- Continuity in the topology on units includes continuity of the
inverse matrix. The determinant is nonzero throughout the positive layer. -/
theorem continuous_oneAdd (r : ℤ) (hr : 0 < r) :
    Continuous (fun X : {X : Mat F n // InIwahoriPower F n r X} =>
      oneAdd F n r hr X.val X.property) := by
  have h : Continuous (fun X : {X : Mat F n // InIwahoriPower F n r X} =>
      (1 : Mat F n) + X.val) :=
    continuous_const.add continuous_subtype_val
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp only [Matrix.GeneralLinearGroup.coe_inv, oneAdd_val, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.matrix_det.inv₀ fun X => det_one_add_ne_zero F n hr X.property).smul h.matrix_adjugate

/-- Coordinates on the positive Iwahori subgroup with its subspace topology. -/
def oneAddHomeomorph (r : ℤ) (hr : 0 < r) :
    {X : Mat F n // InIwahoriPower F n r X} ≃ₜ U F n r hr where
  toEquiv := oneAddEquiv F n r hr
  continuous_toFun := (continuous_oneAdd F n r hr).subtype_mk _
  continuous_invFun :=
    ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

theorem isCompact_U (r : ℤ) (hr : 0 < r) :
    IsCompact (U F n r hr : Set (GroupN F n)) := by
  haveI : CompactSpace {X : Mat F n // InIwahoriPower F n r X} :=
    isCompact_iff_compactSpace.mp (isCompact_layer F n r)
  exact isCompact_iff_compactSpace.mpr (oneAddHomeomorph F n r hr).compactSpace

theorem isOpen_U (r : ℤ) (hr : 0 < r) :
    IsOpen (U F n r hr : Set (GroupN F n)) :=
  (isOpen_layer F n r).preimage (Units.continuous_val.sub (continuous_const (y := 1)))

end Topology

section Transform

def layer (r : ℤ) : Set (Mat F n) := {X | InIwahoriPower F n r X}

def Schwartz (f : Mat F n → ℂ) : Prop :=
  IsLocallyConstant f ∧ ∃ K : Set (Mat F n), IsCompact K ∧ ∀ X ∉ K, f X = 0

def test (ψ : LocalAddCharData F) (r : ℤ) (a B X : Mat F n) : ℂ :=
  if InIwahoriPower F n r (X - a) then
    (ψ.character (-((X - a) * B).trace) : ℂ) else 0

theorem add_layer_iff (r : ℤ) (X Z : Mat F n) (hZ : InIwahoriPower F n r Z) :
    InIwahoriPower F n r (X + Z) ↔ InIwahoriPower F n r X := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using sub_mem F n h hZ
  · exact fun h => add_mem F n h hZ

variable [NeZero n]

theorem test_schwartz (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : ℤ) (a B : Mat F n) : Schwartz F n (test F n ψ r a B) := by
  constructor
  · obtain ⟨d, hd⟩ := exists_layer F n B
    let s := max r ((d : ℤ) + 1)
    rw [IsLocallyConstant.iff_exists_open]
    intro X
    refine ⟨(fun Y : Mat F n => Y - X) ⁻¹' layer F n s,
      (isOpen_layer F n s).preimage (continuous_id.sub continuous_const), ?_, ?_⟩
    · change InIwahoriPower F n s (X - X)
      simp [InIwahoriPower]
    · intro Y hY
      change InIwahoriPower F n s (Y - X) at hY
      have hZ := inIwahoriPower_antitone F n (show r ≤ s from le_max_left _ _) hY
      have hb := (trace_dual F n ψ hψ s B).mpr
        (inIwahoriPower_antitone F n (by unfold s; omega) hd) (Y-X) hY
      have he : Y - a = (X - a) + (Y - X) := by abel
      rw [test, test, he, add_layer_iff F n r _ _ hZ, add_mul, Matrix.trace_add, neg_add,
        ContinuousAddChar.map_add_eq_mul]
      have hneg : ψ.character (-((Y - X) * B).trace) = 1 :=
        (AddChar.map_neg_eq_inv ψ.character.toAddChar _).trans (inv_eq_one.mpr hb)
      rw [hneg, mul_one]
  · refine ⟨(fun Y : Mat F n => Y + a) '' layer F n r,
      (isCompact_layer F n r).image (continuous_id.add continuous_const), ?_⟩
    intro X hX
    exact if_neg fun h => hX ⟨X-a, h, sub_add_cancel _ _⟩

variable [MeasurableSpace (Mat F n)] [BorelSpace (Mat F n)]

def fourier (ψ : LocalAddCharData F) (μ : Measure (Mat F n)) (f : Mat F n → ℂ)
    (Y : Mat F n) : ℂ :=
  ∫ X, f X * (ψ.character (X * Y).trace : ℂ) ∂μ

/-- Fourier inversion at the origin. -/
def SelfDual (ψ : LocalAddCharData F) (μ : Measure (Mat F n)) : Prop :=
  ∀ f, Schwartz F n f → (∫ Y, fourier F n ψ μ f Y ∂μ) = f 0

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (μ : Measure (Mat F n)) [μ.IsAddHaarMeasure]

include hψ in
theorem orthogonality (r : ℤ) (Y : Mat F n) :
    (∫ X, if InIwahoriPower F n r X then (ψ.character (X * Y).trace : ℂ) else 0 ∂μ) =
      if InIwahoriPower F n (1-r) Y then (μ.real (layer F n r) : ℂ) else 0 := by
  by_cases hY : InIwahoriPower F n (1-r) Y
  · rw [if_pos hY]
    have he (X : Mat F n) :
        (if InIwahoriPower F n r X then (ψ.character (X * Y).trace : ℂ) else 0) =
        (layer F n r).indicator (fun _ => (1 : ℂ)) X := by
      rw [Set.indicator]
      by_cases hx : InIwahoriPower F n r X
      · rw [if_pos hx, if_pos (show X ∈ layer F n r from hx),
          (trace_dual F n ψ hψ r Y).mpr hY X hx, Units.val_one]
      · rw [if_neg hx, if_neg (show X ∉ layer F n r from hx)]
    simp_rw [he]
    rw [integral_indicator_const 1 (show MeasurableSet (layer F n r) from
      (isOpen_layer F n r).measurableSet), Complex.real_smul, mul_one]
  · rw [if_neg hY]
    rw [← trace_dual F n ψ hψ] at hY
    push Not at hY
    obtain ⟨Z, hZ, hn⟩ := hY
    let f := fun X : Mat F n =>
      if InIwahoriPower F n r X then (ψ.character (X * Y).trace : ℂ) else 0
    let c : ℂ := ψ.character (Z * Y).trace
    have hc : c ≠ 1 := fun eq => hn (Units.ext eq)
    have ht (X : Mat F n) : f (Z + X) = c * f X := by
      unfold f c
      rw [add_mul, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul, Units.val_mul,
        add_comm Z X, add_layer_iff F n r X Z hZ]
      split <;> simp
    have he := integral_add_left_eq_self (μ := μ) f Z
    simp_rw [ht] at he
    rw [integral_const_mul] at he
    by_contra h
    exact hc ((mul_eq_right₀ h).mp he)

include hψ in
theorem fourier_test (r : ℤ) (a B Y : Mat F n) :
    fourier F n ψ μ (test F n ψ r a B) Y =
      if InIwahoriPower F n (1-r) (Y-B) then
        (μ.real (layer F n r) : ℂ) * (ψ.character (a * Y).trace : ℂ) else 0 := by
  rw [fourier, ← integral_add_left_eq_self _ a]
  have he (X : Mat F n) : test F n ψ r a B (a + X) * (ψ.character ((a + X) * Y).trace : ℂ) =
      (ψ.character (a * Y).trace : ℂ) *
        (if InIwahoriPower F n r X then (ψ.character (X * (Y - B)).trace : ℂ) else 0) := by
    rw [test, add_sub_cancel_left]
    split
    · rw [← Units.val_mul, ← Units.val_mul, ← ContinuousAddChar.map_add_eq_mul,
        ← ContinuousAddChar.map_add_eq_mul, add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub]
      congr 2
      abel
    · rw [zero_mul, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, orthogonality F n ψ hψ μ]
  split <;> simp [mul_comm]

include hψ in
theorem dual_volume (hd : SelfDual F n ψ μ) (r : ℤ) :
    (μ.real (layer F n r) : ℂ) * (μ.real (layer F n (1-r)) : ℂ) = 1 := by
  have he := hd _ (test_schwartz F n ψ hψ r 0 0)
  have hzero : ψ.character 0 = 1 := ψ.character.toAddChar.map_zero_eq_one
  have ht (Y : Mat F n) :
      fourier F n ψ μ (test F n ψ r 0 0) Y =
        (layer F n (1-r)).indicator (fun _ => (μ.real (layer F n r) : ℂ)) Y := by
    rw [fourier_test F n ψ hψ μ]
    simp only [sub_zero, zero_mul, Matrix.trace_zero, hzero, Units.val_one, mul_one]
    rfl
  simp_rw [ht] at he
  rw [integral_indicator_const _ (show MeasurableSet (layer F n (1-r)) from
    (isOpen_layer F n _).measurableSet), Complex.real_smul, mul_comm] at he
  simpa [test, InIwahoriPower, hzero] using he

end Transform

section Coefficients

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GroupN F n) V)

def IsSmooth : Prop := ∀ v : V, IsOpen {g : GroupN F n | ρ g v = v}

/-- The linear functional in a matrix coefficient is fixed by an open subgroup. -/
def IsCoefficient (f : GroupN F n → ℂ) : Prop :=
  ∃ (v : V) (l : Module.Dual ℂ V), (∀ g, f g = l (ρ g v)) ∧
    ∃ K : Subgroup (GroupN F n), IsOpen (K : Set (GroupN F n)) ∧
      ∀ g ∈ K, ∀ w, l (ρ g w) = l w

/-- A normalized coefficient with prescribed left translation, including
the trivial phase for a fixed vector. -/
def LinearPhase (ψ : LocalAddCharData F) (β : Mat F n) (N : ℤ) (hn : 0 < N)
    (f : GroupN F n → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ u ∈ U F n N hn, ∀ g,
    f (u * g) = (ψ.character (β * (u.val - 1)).trace : ℂ) * f g

theorem continuous_coefficient (hs : IsSmooth F n ρ) (v : V) (p : Module.Dual ℂ V) :
    Continuous (fun g : GroupN F n => p (ρ g v)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' {x : GroupN F n | ρ x v = v},
    (hs v).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  intro x hx
  have h := congrArg (ρ g) (show ρ (g⁻¹ * x) v = v from hx)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
  exact congrArg p h

theorem IsCoefficient.continuous (hs : IsSmooth F n ρ) {f : GroupN F n → ℂ}
    (hf : IsCoefficient F n ρ f) : Continuous f := by
  obtain ⟨v, l, he, -⟩ := hf
  rw [funext he]
  exact continuous_coefficient F n ρ hs v l

theorem LinearPhase.on_U {ψ : LocalAddCharData F} {β : Mat F n}
    {N : ℤ} {hn : 0 < N} {f : GroupN F n → ℂ}
    (hf : LinearPhase F n ψ β N hn f) {u : GroupN F n} (hu : u ∈ U F n N hn) :
    f u = (ψ.character (β * (u.val - 1)).trace : ℂ) := by
  simpa only [mul_one, hf.1] using hf.2 u hu 1

/-- Haar averaging extends an eigenline to an eigenfunctional with the same
character in the formula for left translation. -/
theorem eigenfunctional (hs : IsSmooth F n ρ)
    (K : Subgroup (GroupN F n)) (hK : IsCompact (K : Set (GroupN F n)))
    (χ : GroupN F n → ℂ) (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ K, ρ u v = χ u • v) :
    ∃ l : Module.Dual ℂ V, l v = 1 ∧ ∀ u ∈ K, ∀ w, l (ρ u w) = χ u * l w := by
  have hp : ¬ ∀ p : Module.Dual ℂ V, p v = 0 := mt (Module.forall_dual_apply_eq_zero_iff ℂ v).mp hv
  obtain ⟨p,hp⟩ := not_forall.mp hp
  let t : Module.Dual ℂ V := (p v)⁻¹ • p
  have ht : t v = 1 := by
    unfold t
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace K := borel _
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⊤
  have hμ : μ.real Set.univ = 1 := by
    rw [Measure.real_def, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact (congrArg ENNReal.toReal Measure.haarMeasure_self).trans ENNReal.toReal_one
  let A (w : V) (g : K) := t (ρ g.val v) * t (ρ g.val⁻¹ w)
  have hint (w : V) : Integrable (A w) μ := by
    have hc : Continuous (A w) :=
      ((continuous_coefficient F n ρ hs v t).comp continuous_subtype_val).mul
        ((continuous_coefficient F n ρ hs w t).comp continuous_subtype_val.inv)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l : Module.Dual ℂ V :=
    { toFun := fun w => ∫ g, A w g ∂μ
      map_add' := by
        intro w z
        have h (g : K) : A (w+z) g = A w g + A z g := by
          simp only [A, map_add, mul_add]
        simp_rw [h]
        exact integral_add (hint w) (hint z)
      map_smul' := by
        intro c w
        have h (g : K) : A (c • w) g = c * A w g := by
          simp only [A, map_smul, smul_eq_mul]
          ring
        simp_rw [h]
        exact integral_const_mul c _ }
  have hχ (g : K) : t (ρ g.val v) = χ g.val := by
    rw [heig _ g.property, map_smul, ht, smul_eq_mul, mul_one]
  refine ⟨l, ?_, ?_⟩
  · have h (g : K) : A v g = 1 := by
      have he : t (ρ g.val⁻¹ (ρ g.val v)) = 1 := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, ht]
      rw [heig g.val g.property, map_smul, map_smul, smul_eq_mul] at he
      unfold A
      rw [hχ, he]
    change (∫ g, A v g ∂μ) = 1
    simp_rw [h]
    rw [integral_const, hμ, one_smul]
  · intro u hu w
    let k : K := ⟨u,hu⟩
    have h (g : K) : A (ρ u w) (k * g) = χ u * A w g := by
      unfold A
      rw [hχ g, Subgroup.coe_mul, mul_inv_rev, ← Module.End.mul_apply, ← map_mul ρ,
        show g.val⁻¹ * k.val⁻¹ * u = g.val⁻¹ from inv_mul_cancel_right _ _, map_mul, Module.End.mul_apply,
        heig g.val g.property, map_smul, map_smul, smul_eq_mul, hχ k, show k.val = u from rfl]
      ring
    change (∫ g, A (ρ u w) g ∂μ) = χ u * ∫ g, A w g ∂μ
    rw [← integral_mul_left_eq_self _ k]
    simp_rw [h]
    exact integral_const_mul _ _

variable [NeZero n]

/-- An occurring trace character gives a smooth matrix coefficient with its
left transformation law, normalized to take value one at the identity. -/
theorem exists_coefficient (hs : IsSmooth F n ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (N : ℤ) (hn : 0 < N) (β : Mat F n) (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F n N hn, ρ u v = (ψ.character (β * (u.val - 1)).trace : ℂ) • v) :
    ∃ f, LinearPhase F n ψ β N hn f ∧ IsCoefficient F n ρ f := by
  obtain ⟨l,hl,hleft⟩ := eigenfunctional F n ρ hs (U F n N hn) (isCompact_U F n N hn)
    (fun u => (ψ.character (β * (u.val - 1)).trace : ℂ)) v hv heig
  refine ⟨fun g => l (ρ g v), ⟨by simp only [map_one, Module.End.one_apply, hl], ?_⟩,
    v, l, fun _ => rfl, ?_⟩
  · intro u hu g
    simp only [map_mul, Module.End.mul_apply, hleft u hu]
  · obtain ⟨d,hβ⟩ := exists_layer F n β
    let M := max N ((d : ℤ) + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hm : 0 < M := hn.trans_le hNM
    have hdual : InIwahoriPower F n (1 - M) β :=
      inIwahoriPower_antitone F n (by unfold M; omega) hβ
    refine ⟨U F n M hm, isOpen_U F n M hm, ?_⟩
    intro u hu w
    have htr := (trace_dual F n ψ hψ M β).mpr hdual _
      ((mem_U F n M hm u).mp hu)
    rw [hleft u (U_antitone F n hn hm hNM hu), Matrix.trace_mul_comm, htr, Units.val_one, one_mul]

omit [NeZero n] in
/-- A fixed vector yields a coefficient equal to one on the full subgroup. -/
theorem exists_fixed_coefficient (hs : IsSmooth F n ρ)
    (N : ℤ) (hn : 0 < N) (v : V) (hv : v ≠ 0) (hfix : ∀ u ∈ U F n N hn, ρ u v = v) :
    ∃ f, IsCoefficient F n ρ f ∧ f 1 = 1 ∧ ∀ u ∈ U F n N hn, ∀ g, f (u*g) = f g := by
  obtain ⟨l,hl,hleft⟩ := eigenfunctional F n ρ hs (U F n N hn) (isCompact_U F n N hn)
    (fun _ => 1) v hv (by simpa using hfix)
  refine ⟨fun g => l (ρ g v), ⟨v, l, fun _ => rfl, U F n N hn, isOpen_U F n N hn,
    fun u hu w => by simpa using hleft u hu w⟩, ?_, ?_⟩
  · simp [hl]
  intro u hu g
  simp only [map_mul, Module.End.mul_apply, hleft u hu, one_mul]

end Coefficients

end
end GL3LLC.GeneralIwahori
