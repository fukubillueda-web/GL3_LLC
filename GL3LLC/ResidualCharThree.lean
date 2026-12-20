import LanglandsFirstMainLemma.FiniteField.CharacterAPI
import Mathlib.FieldTheory.Finite.Trace

namespace GL3LLC.ResidualCharThree

open LanglandsFirstMainLemma

variable (k : Type*) [Field k] [Fintype k] [CharP k 3]

local instance : Algebra (ZMod 3) k := ZMod.algebra k 3

/-- Absolute trace from a finite field of characteristic three to its prime field. -/
noncomputable abbrev absoluteTraceThree : k →ₗ[ZMod 3] ZMod 3 :=
  Algebra.trace (ZMod 3) k

/-- Absolute trace is invariant under the characteristic-three Frobenius. -/
@[simp] theorem absoluteTraceThree_cube (x : k) :
    absoluteTraceThree k (x ^ 3) = absoluteTraceThree k x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    (Algebra.trace_eq_of_algEquiv
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) k) x)

/-- Pullback of any prime-field additive character along absolute trace. -/
noncomputable def absoluteTraceAddCharThree
    (psi0 : FiniteAddChar (ZMod 3)) : FiniteAddChar k :=
  traceAddChar (ZMod 3) k psi0

@[simp] theorem absoluteTraceAddCharThree_apply
    (psi0 : FiniteAddChar (ZMod 3)) (x : k) :
    absoluteTraceAddCharThree k psi0 x =
      psi0 (absoluteTraceThree k x) := rfl

/-- Every absolute-trace additive character is Frobenius invariant. -/
@[simp] theorem absoluteTraceAddCharThree_cube
    (psi0 : FiniteAddChar (ZMod 3)) (x : k) :
    absoluteTraceAddCharThree k psi0 (x ^ 3) =
      absoluteTraceAddCharThree k psi0 x := by
  simp only [absoluteTraceAddCharThree_apply, absoluteTraceThree_cube]

/-- Lift a complex-valued finite additive character to complex units. -/
noncomputable def finiteAddCharToUnits {A : Type*} [AddCommGroup A]
    (psi : AddChar A ℂ) : AddChar A ℂˣ where
  toFun x := Units.mk0 (psi x) (by
    intro hx
    have hmul := AddChar.map_add_eq_mul psi x (-x)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, hx, zero_mul] at hmul
    exact one_ne_zero hmul)
  map_zero_eq_one' := by
    apply Units.ext
    simp
  map_add_eq_mul' x y := by
    apply Units.ext
    exact AddChar.map_add_eq_mul psi x y

@[simp] theorem finiteAddCharToUnits_coe
    {A : Type*} [AddCommGroup A] (psi : AddChar A ℂ) (x : A) :
    ((finiteAddCharToUnits psi x : ℂˣ) : ℂ) = psi x := rfl

/-- Unit-valued form of the manuscript residue character. -/
noncomputable def absoluteTraceAddCharThreeUnits
    (psi0 : FiniteAddChar (ZMod 3)) : AddChar k ℂˣ :=
  finiteAddCharToUnits (absoluteTraceAddCharThree k psi0)

/-- The unit-valued absolute-trace character used by the correction
character is Frobenius invariant. -/
@[simp] theorem absoluteTraceAddCharThreeUnits_cube
    (psi0 : FiniteAddChar (ZMod 3)) (x : k) :
    absoluteTraceAddCharThreeUnits k psi0 (x ^ 3) =
      absoluteTraceAddCharThreeUnits k psi0 x := by
  apply Units.ext
  exact absoluteTraceAddCharThree_cube k psi0 x

theorem absoluteTraceAddCharThreeUnits_map_of_ringEquiv
    {l : Type*} [Field l] [Fintype l] [CharP l 3]
    (e : k ≃+* l)
    (he : ∀ z : ZMod 3,
      e (algebraMap (ZMod 3) k z) = algebraMap (ZMod 3) l z)
    (psi0 : FiniteAddChar (ZMod 3)) (x : k) :
    absoluteTraceAddCharThreeUnits l psi0 (e x) =
      absoluteTraceAddCharThreeUnits k psi0 x := by
  let eAlg : k ≃ₐ[ZMod 3] l :=
    { e with commutes' := fun z => he z }
  apply Units.ext
  change absoluteTraceAddCharThree l psi0 (e x) =
    absoluteTraceAddCharThree k psi0 x
  simp only [absoluteTraceAddCharThree_apply]
  congr 1
  exact Algebra.trace_eq_of_algEquiv eAlg x

end GL3LLC.ResidualCharThree
