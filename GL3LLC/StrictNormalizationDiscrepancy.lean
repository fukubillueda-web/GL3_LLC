import GL3LLC.NonGaloisTraceLattice
import LanglandsFirstMainLemma.Lamprecht.FiniteDuality
import Mathlib.Tactic

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma

namespace GL3LLC.StrictNormalizationDiscrepancy

/-!
# The depth-j discrepancy in strict normalization

The induction step in the manuscript has two separate ingredients.  The
quadratic calculation says that the quotient of the two sides is additive on
the `j`-th layer, and the identity already known at depth `j+1` says that this
character kills the next layer.  This file turns those two facts into an
actual finite additive character and then uses the finite trace pairing to
choose its coefficient.

The coefficient is not postulated.  It is obtained from
`lamprechtPairingLeft_bijective`; the coefficient quotient is the inverse
different quotient, since the denominator is the unit `1` and the additive
conductor is retained in the quotient indices.
-/

section Discrepancy

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (j : ℤ)

/-- A depth-`j` discrepancy before passing to the finite quotient.

`value` is allowed to be defined on all of `E`; the two laws only assert what
is needed on `𝔭_E^j`.  The second law is precisely the quadratic/phase error
calculation in the manuscript. -/
structure DepthDiscrepancy where
  value : E → ℂˣ
  value_zero : value 0 = 1
  value_succ : ∀ {x : E}, x ∈ lattice E (j + 1) → value x = 1
  add_on_layer : ∀ {x y : E},
    x ∈ lattice E j → y ∈ lattice E j →
      value (x + y) = value x * value y

namespace DepthDiscrepancy

variable (D : DepthDiscrepancy E j)

theorem congruent_invariant
    {x y : lattice E j}
    (hxy : CongruentAtDepth (j + 1) (x : E) (y : E)) :
    D.value x = D.value y := by
  have hsub : (x : E) - (y : E) ∈ lattice E (j + 1) := by
    exact (congruentAtDepth_iff_sub_mem_lattice E (j + 1)
      (x : E) (y : E)).1 hxy
  have hsubj : (x : E) - (y : E) ∈ lattice E j :=
    lattice_antitone E (by omega) hsub
  have hadd := D.add_on_layer hsubj y.property
  have hzero : D.value ((x : E) - (y : E)) = 1 :=
    D.value_succ hsub
  calc
    D.value x = D.value (((x : E) - (y : E)) + (y : E)) := by
      congr 1
      ring
    _ = D.value ((x : E) - (y : E)) * D.value (y : E) := hadd
    _ = D.value y := by rw [hzero, one_mul]

/-- The discrepancy character on `𝔭_E^j/𝔭_E^(j+1)`. -/
noncomputable def quotientCharacter :
    AddChar (LatticeQuotient E j (j + 1) (by omega)) ℂˣ where
  toFun := latticeQuotientLift E (by omega)
    (fun x : lattice E j => D.value (x : E))
    (fun x y hxy => DepthDiscrepancy.congruent_invariant E j D hxy)
  map_zero_eq_one' := by
    change latticeQuotientLift E (by omega)
      (fun x : lattice E j => D.value (x : E)) _
      (latticeQuotientMk E (by omega) 0) = 1
    rw [latticeQuotientLift_mk]
    exact D.value_zero
  map_add_eq_mul' := by
    intro x y
    obtain ⟨x, rfl⟩ := latticeQuotientMk_surjective E (by omega) x
    obtain ⟨y, rfl⟩ := latticeQuotientMk_surjective E (by omega) y
    rw [← latticeQuotientMk_add, latticeQuotientLift_mk,
      latticeQuotientLift_mk, latticeQuotientLift_mk]
    exact D.add_on_layer x.property y.property

@[simp] theorem quotientCharacter_mk (x : lattice E j) :
    quotientCharacter E j D (latticeQuotientMk E (by omega) x) = D.value (x : E) :=
  rfl

end DepthDiscrepancy

end Discrepancy

section TraceDiscard

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E]
  [Module.Free F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- A valuation bound on a discarded term, together with the inverse-different
trace estimate, makes its base additive-character value trivial.  This is the
formal form of the manuscript's sentence that the discarded trace terms lie
in the conductor ideal. -/
theorem trace_discard_trivial_of_lattice
    (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (D : ℤ)
    (hDord : ord E (Polynomial.aeval (pi : E)
        (Polynomial.derivative (minpoly F (pi : E)))) =
      (D : WithTop ℤ))
    (psiF : LocalAddCharData F)
    {a : ℤ} {t : E}
    (ht : t ∈ lattice E a)
    (hdepth : -psiF.conductor ≤
      (a + D) / (ramificationIndex F E : ℤ)) :
    psiF.character (Algebra.trace F E t) = 1 := by
  have htrace :=
    GL3LLC.NonGaloisTraceLattice.trace_mem_lattice_floor_of_separable
      F E hres pi hpi D hDord ht
  exact psiF.isConductor.trivialOnLattice_iff.mpr hdepth _ htrace

end TraceDiscard

section Multiplier

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/- The unit `1` is the denominator in the Lamprecht pairing.  Writing this
   helper explicitly keeps the inverse-different shift visible in the theorem
   below. -/
theorem exists_trace_pairing_multiplier
    (psiE : LocalAddCharData E)
    (j : ℤ) (D : DepthDiscrepancy E j) :
    ∃ z : E, z ∈ lattice E (-psiE.conductor - j - 1) ∧
      ∀ y : E, y ∈ lattice E j →
        D.value y = psiE.character (z * y) := by
  let hq : j ≤ j + 1 := by omega
  let hΓ : ord E (1 : E) =
      ((-psiE.conductor + psiE.conductor : ℤ) : WithTop ℤ) := by
    simp
  let target : AddChar (LatticeQuotient E j (j + 1) hq) ℂ :=
    unitAddCharToComplex _ (DepthDiscrepancy.quotientCharacter E j D)
  obtain ⟨c, hc⟩ :=
    (lamprechtPairingLeft_bijective E psiE hq (1 : Eˣ) hΓ).2 target
  obtain ⟨c₀, rfl⟩ :=
    latticeQuotientMk_surjective E (show -psiE.conductor - (j + 1) ≤
      -psiE.conductor - j by omega) c
  have hc₀ : (c₀ : E) ∈ lattice E (-psiE.conductor - (j + 1)) := c₀.property
  let z : E := c₀
  have hz : z ∈ lattice E (-psiE.conductor - j - 1) := by
    simpa [z, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hc₀
  refine ⟨z, hz, ?_⟩
  intro y hy
  let y₀ : lattice E j := ⟨y, hy⟩
  have heval := congrArg
    (fun χ : AddChar (LatticeQuotient E j (j + 1) hq) ℂ =>
      χ (latticeQuotientMk E hq y₀)) hc
  rw [lamprechtPairingLeft_apply, lamprechtPairing_mk_mk] at heval
  dsimp [target, unitAddCharToComplex] at heval
  have heval' :
      (psiE.character (z * y) : ℂ) =
        (DepthDiscrepancy.quotientCharacter E j D
          (latticeQuotientMk E hq y₀) : ℂ) := by
    simpa [z, y₀, div_eq_mul_inv] using heval
  have hqval :
      DepthDiscrepancy.quotientCharacter E j D
          (latticeQuotientMk E hq y₀) = D.value y := by
    simpa using (DepthDiscrepancy.quotientCharacter_mk E j D y₀)
  apply Units.ext
  rw [hqval] at heval'
  exact heval'.symm

end Multiplier

section StrictStep

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-!
The following theorem is the exact adapter needed by the descending induction.
`hdeep` is the already established identity one layer deeper.  `hquadratic`
is only the finite quadratic-error calculation: it says that the quotient of
the two sides is additive on the current layer.  The multiplier is then
constructed by the preceding theorem.
-/
theorem strict_step_multiplier
    (psiE : LocalAddCharData E)
    (j : ℤ)
    (lhs phase : E → ℂˣ)
    (hdeep : ∀ y : E, y ∈ lattice E (j + 1) → lhs y = phase y)
    (hzero : lhs 0 / phase 0 = 1)
    (hquadratic : ∀ {x y : E},
      x ∈ lattice E j → y ∈ lattice E j →
        (lhs (x + y) / phase (x + y)) =
          (lhs x / phase x) * (lhs y / phase y))
    {y : E} (hy : y ∈ lattice E j) :
    ∃ z : E, z ∈ lattice E (-psiE.conductor - j - 1) ∧
      ∃ lambda : ℂˣ,
        lhs y = phase y * lambda ∧
          lambda = psiE.character (z * y) := by
  let d : DepthDiscrepancy E j :=
    { value := fun x => lhs x / phase x
      value_zero := hzero
      value_succ := by
        intro x hx
        rw [hdeep x hx]
        apply Units.ext
        simp
      add_on_layer := by
        intro x y hx hy
        exact hquadratic hx hy }
  obtain ⟨z, hz, hrepr⟩ := exists_trace_pairing_multiplier E psiE j d
  refine ⟨z, hz, d.value y, ?_, hrepr y hy⟩
  dsimp [d]
  calc
    lhs y = (lhs y / phase y) * phase y :=
      (div_mul_cancel (lhs y) (phase y)).symm
    _ = phase y * (lhs y / phase y) := by ac_rfl

end StrictStep

end GL3LLC.StrictNormalizationDiscrepancy
