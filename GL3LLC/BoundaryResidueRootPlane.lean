import GL3LLC.BoundaryTameSplittingCompletion2
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness

/-!
# Construction of the boundary residue root plane

The separable additive equation in `lem:boundary-tame-splitting` has a
two-dimensional root space over `ZMod 3` as soon as its polynomial splits.
This file constructs that space, rather than assuming a
`BoundaryLeadingRootPlane`.  In particular, the splitting field of the
residue polynomial supplies the required plane and is finite when the
original residue field is finite.

The realization of this finite residue extension by an unramified extension
of the original local field is a separate local-field existence theorem.
-/

namespace GL3LLC.BoundaryResidueRootPlane

open Polynomial IsLocalRing
open GL3LLC.BoundaryTameDescent
open GL3LLC.BoundaryTameSplittingCompletion2

noncomputable section

variable {K : Type*} [Field K] [CharP K 3]

local instance : Algebra (ZMod 3) K := ZMod.algebra K 3

omit [CharP K 3] in
theorem boundaryAdditivePolynomial_monic (s A : K) :
    (boundaryAdditivePolynomial s A).Monic :=
  integralBoundaryAdditivePolynomial_monic s A

omit [CharP K 3] in
theorem boundaryAdditivePolynomial_natDegree (s A : K) :
    (boundaryAdditivePolynomial s A).natDegree = 9 :=
  integralBoundaryAdditivePolynomial_natDegree s A

theorem boundaryAdditivePolynomial_separable {s A : K} (hA : A ≠ 0) :
    (boundaryAdditivePolynomial s A).Separable := by
  rw [Polynomial.separable_def', boundaryAdditivePolynomial_derivative_char_three]
  refine ⟨0, Polynomial.C ((A ^ 2)⁻¹), ?_⟩
  simp only [zero_mul, zero_add, ← Polynomial.C_mul]
  rw [inv_mul_cancel₀ (pow_ne_zero 2 hA), Polynomial.C_1]

/-- The additive leading-coefficient equation, as an additive homomorphism. -/
def boundaryAdditiveHom (s A : K) : K →+ K where
  toFun := boundaryAdditiveEquation s A
  map_zero' := by simp [boundaryAdditiveEquation]
  map_add' := boundaryAdditiveEquation_add s A

/-- The roots themselves form a subspace over the prime field. -/
def boundaryRootModule (s A : K) : Submodule (ZMod 3) K :=
  LinearMap.ker ((boundaryAdditiveHom s A).toZModLinearMap 3)

@[simp] theorem mem_boundaryRootModule (s A x : K) :
    x ∈ boundaryRootModule s A ↔ boundaryAdditiveEquation s A x = 0 := Iff.rfl

/-- Identification with the polynomial's actual roots, including zero. -/
def boundaryRootModuleEquivRootSet (s A : K) :
    boundaryRootModule s A ≃ (boundaryAdditivePolynomial s A).rootSet K := by
  apply Equiv.setCongr
  ext x
  change boundaryAdditiveEquation s A x = 0 ↔ _
  rw [Polynomial.mem_rootSet_of_ne (boundaryAdditivePolynomial_monic s A).ne_zero]
  simp [Polynomial.aeval_def, boundaryAdditivePolynomial_eval]

instance boundaryRootModule_finite (s A : K) : Finite (boundaryRootModule s A) :=
  Finite.of_equiv ((boundaryAdditivePolynomial s A).rootSet K)
    (boundaryRootModuleEquivRootSet s A).symm

theorem boundaryRootModule_card {s A : K} (hA : A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial s A).Splits) :
    Nat.card (boundaryRootModule s A) = 9 := by
  rw [Nat.card_congr (boundaryRootModuleEquivRootSet s A), Nat.card_eq_fintype_card]
  have hs : ((boundaryAdditivePolynomial s A).map (algebraMap K K)).Splits := by
    simpa using hsplit
  rw [Polynomial.card_rootSet_eq_natDegree
    (boundaryAdditivePolynomial_separable hA) hs,
    boundaryAdditivePolynomial_natDegree]

theorem boundaryRootModule_finrank {s A : K} (hA : A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial s A).Splits) :
    Module.finrank (ZMod 3) (boundaryRootModule s A) = 2 := by
  have hcard := boundaryRootModule_card hA hsplit
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 3) hcard

/-- Choosing a basis of the actual root space constructs the plane needed by
the Hensel argument.  Splitting and `A ≠ 0` are the only inputs. -/
def boundaryLeadingRootPlaneOfSplits {s A : K} (hA : A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial s A).Splits) :
    BoundaryLeadingRootPlane K s A := by
  let e : TwistPlane ≃ₗ[ZMod 3] boundaryRootModule s A :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [boundaryRootModule_finrank hA hsplit]
      simp [TwistPlane])
  exact
    { root := fun x ↦ (e x : K)
      root_zero := by simp
      root_add := by intro x y; simp
      root_injective := Subtype.val_injective.comp e.injective
      root_equation := fun x ↦ (e x).property }

theorem boundaryLeadingRootPlaneOfSplits_root_isUnit {s A : K} (hA : A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial s A).Splits)
    {x : TwistPlane} (hx : x ≠ 0) :
    IsUnit ((boundaryLeadingRootPlaneOfSplits hA hsplit).root x) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply hx
  apply (boundaryLeadingRootPlaneOfSplits hA hsplit).root_injective
  simpa only [(boundaryLeadingRootPlaneOfSplits hA hsplit).root_zero] using hz

theorem boundaryLeadingRootPlaneOfSplits_derivative_isUnit {s A : K} (hA : A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial s A).Splits) (x : TwistPlane) :
    IsUnit ((boundaryAdditivePolynomial s A).derivative.eval
      ((boundaryLeadingRootPlaneOfSplits hA hsplit).root x)) := by
  rw [boundaryAdditivePolynomial_derivative_char_three, Polynomial.eval_C]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hA)

/-- The residue splitting field is a concrete finite extension when `K` is
finite, supplied by Mathlib's splitting-field construction. -/
abbrev BoundaryResidueSplittingField (s A : K) :=
  (boundaryAdditivePolynomial s A).SplittingField

omit [CharP K 3] in
theorem boundaryAdditivePolynomial_map {L : Type*} [Field L]
    (i : K →+* L) (s A : K) :
    (boundaryAdditivePolynomial s A).map i =
      boundaryAdditivePolynomial (i s) (i A) := by
  simp [boundaryAdditivePolynomial]

def boundaryResidueSplittingPlane (s A : K) (hA : A ≠ 0) :
    BoundaryLeadingRootPlane (BoundaryResidueSplittingField s A)
      (algebraMap K _ s) (algebraMap K _ A) := by
  apply boundaryLeadingRootPlaneOfSplits
  · simpa only [map_zero] using
      (algebraMap K (BoundaryResidueSplittingField s A)).injective.ne hA
  · rw [← boundaryAdditivePolynomial_map]
    exact Polynomial.SplittingField.splits (boundaryAdditivePolynomial s A)

omit [CharP K 3] in
theorem boundaryResidueSplittingField_finite [Finite K] (s A : K) :
    Finite (BoundaryResidueSplittingField s A) := inferInstance

omit [CharP K 3] in
theorem boundaryResidueSplittingField_finiteDimensional (s A : K) :
    FiniteDimensional K (BoundaryResidueSplittingField s A) := inferInstance

/-- The Hensel lifts now follow from residue splitting; no root plane needs
to be assumed. -/
def boundaryHenselLiftsOfResidueSplits
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial (residue R s) (residue R A)).Splits) :
    BoundaryAdditiveHenselLifts R s A (boundaryLeadingRootPlaneOfSplits hA hsplit) :=
  boundaryAdditiveHenselLifts s A hA (boundaryLeadingRootPlaneOfSplits hA hsplit)


/-- The actual octic splits with simple roots after Hensel lifting from the
constructed residue root plane. No root-plane certificate is an input. -/
theorem boundary_octic_splits_of_residue_splits
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0)
    (hsplit : (boundaryAdditivePolynomial (residue R s) (residue R A)).Splits)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryOctic s A).map i).Splits ∧
      ((integralBoundaryOctic s A).map i).Separable := by
  let D := boundaryHenselLiftsOfResidueSplits s A hA hsplit
  exact ⟨D.octicPolynomial_splits i hi, D.octicPolynomial_separable i hi⟩

end

end GL3LLC.BoundaryResidueRootPlane
