import GL3LLC.BoundaryTameDescentCompletion
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable

/-!
# Actual Hensel construction for the boundary tame splitting polynomial

This file proves the algebraic and Henselian core of
`lem:boundary-tame-splitting`.  A separable additive residue root plane is
lifted point-by-point, with uniqueness in each residue class.  The resulting
characteristic-zero roots are deliberately not asserted to be additive.

After an injective embedding of the Henselian coefficient ring into a field,
the nine lifts are exactly the roots of the degree-nine polynomial.  Its
degree-eight nonzero factor therefore splits and is separable.  What is not
supplied by Mathlib is the local-field existence theorem realizing the
required finite residue splitting field by a finite unramified extension;
the precise realized input to the construction is the Henselian local ring
and `BoundaryLeadingRootPlane` in the statements below.
-/

namespace GL3LLC.BoundaryTameSplittingCompletion2

open Polynomial IsLocalRing
open GL3LLC.BoundaryConstruction
open GL3LLC.BoundaryHensel
open GL3LLC.BoundaryTameDescent

noncomputable section

def integralBoundaryQuartic {R : Type*} [CommRing R] (C D : R) : R[X] :=
  X ^ 4 - Polynomial.C C * X ^ 3 + Polynomial.C (D ^ 2)

def integralBoundaryAdditivePolynomial {R : Type*} [CommRing R] (s A : R) : R[X] :=
  X ^ 9 + Polynomial.C (s ^ 3) * X ^ 3 + Polynomial.C (A ^ 2) * X

def integralBoundaryOctic {R : Type*} [CommRing R] (s A : R) : R[X] :=
  X ^ 8 + Polynomial.C (s ^ 3) * X ^ 2 + Polynomial.C (A ^ 2)

theorem integralBoundaryQuartic_monic {R : Type*} [CommRing R] (C D : R) :
    (integralBoundaryQuartic C D).Monic := by
  rw [integralBoundaryQuartic, sub_eq_add_neg, add_assoc]
  apply Polynomial.monic_X_pow_add
  calc
    degree (-(Polynomial.C C * X ^ 3) + Polynomial.C (D ^ 2)) ≤
        max (degree (-(Polynomial.C C * X ^ 3))) (degree (Polynomial.C (D ^ 2))) :=
      degree_add_le _ _
    _ < (4 : WithBot ℕ) := max_lt
      (calc
        degree (-(Polynomial.C C * X ^ 3)) = degree (Polynomial.C C * X ^ 3) := by
          rw [degree_neg]
        _ ≤ (3 : WithBot ℕ) := degree_C_mul_X_pow_le 3 C
        _ < 4 := by norm_num)
      (degree_C_le.trans_lt (by norm_num))

theorem integralBoundaryAdditivePolynomial_monic {R : Type*} [CommRing R] (s A : R) :
    (integralBoundaryAdditivePolynomial s A).Monic := by
  rw [integralBoundaryAdditivePolynomial, add_assoc]
  apply Polynomial.monic_X_pow_add
  calc
    degree (Polynomial.C (s ^ 3) * X ^ 3 + Polynomial.C (A ^ 2) * X) ≤
        max (degree (Polynomial.C (s ^ 3) * X ^ 3))
          (degree (Polynomial.C (A ^ 2) * X)) := degree_add_le _ _
    _ < (9 : WithBot ℕ) := max_lt
      ((degree_C_mul_X_pow_le 3 (s ^ 3)).trans_lt (by norm_num))
      ((degree_C_mul_X_le (A ^ 2)).trans_lt (by norm_num))

theorem integralBoundaryAdditivePolynomial_eq_X_mul_octic
    {R : Type*} [CommRing R] (s A : R) :
    integralBoundaryAdditivePolynomial s A = X * integralBoundaryOctic s A := by
  simp only [integralBoundaryAdditivePolynomial, integralBoundaryOctic]
  ring

theorem residue_simple_root_has_unique_lift
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) (hf : f.Monic) (y : ResidueField R)
    (hy : (f.map (residue R)).eval y = 0)
    (hsimple : ((f.derivative.map (residue R)).eval y) ≠ 0) :
    ∃! a : R, f.IsRoot a ∧ residue R a = y := by
  obtain ⟨a₀, ha₀⟩ := residue_surjective y
  have hroot : f.eval a₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    rw [← Polynomial.eval_map_apply, ha₀]
    exact hy
  have hsimple₀ : IsUnit (f.derivative.eval a₀) := by
    rw [← notMem_maximalIdeal]
    rw [← residue_eq_zero_iff]
    rw [← Polynomial.eval_map_apply, ha₀]
    exact hsimple
  obtain ⟨a, ha, hares⟩ := simple_root_lift_of_henselian_local f hf a₀ hroot hsimple₀
  have hresa : residue R a = y := by
    rw [← ha₀]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hares
  refine ⟨a, ⟨ha, hresa⟩, ?_⟩
  intro b hb
  have hbres : b - a₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub, hb.2, ha₀, sub_self]
  exact (simple_root_lift_unique_of_local f a₀ a b hsimple₀ ha hb.1 hares hbres).symm

theorem derivative_isUnit_of_residue_simple
    {R : Type*} [CommRing R] [IsLocalRing R]
    (f : R[X]) (y : ResidueField R)
    (hsimple : ((f.derivative.map (residue R)).eval y) ≠ 0)
    (a : R) (ha : residue R a = y) :
    IsUnit (f.derivative.eval a) := by
  rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
  rw [← Polynomial.eval_map_apply, ha]
  exact hsimple

theorem integralBoundaryQuartic_map_residue
    {R : Type*} [CommRing R] [IsLocalRing R] (C D : R) :
    (integralBoundaryQuartic C D).map (residue R) =
      boundaryQuartic (residue R C) (residue R D) := by
  simp [integralBoundaryQuartic, boundaryQuartic]

theorem integralBoundaryAdditivePolynomial_map_residue
    {R : Type*} [CommRing R] [IsLocalRing R] (s A : R) :
    (integralBoundaryAdditivePolynomial s A).map (residue R) =
      boundaryAdditivePolynomial (residue R s) (residue R A) := by
  simp [integralBoundaryAdditivePolynomial, boundaryAdditivePolynomial]

theorem residue_boundaryQuartic_root_is_simple
    {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (ResidueField R) 3]
    (C D : R) (y : ResidueField R) (hD : residue R D ≠ 0)
    (hy : (boundaryQuartic (residue R C) (residue R D)).eval y = 0) :
    (((integralBoundaryQuartic C D).derivative.map (residue R)).eval y) ≠ 0 := by
  have hsep := boundaryQuartic_root_separable_char_three hD hy
  rwa [← integralBoundaryQuartic_map_residue C D,
    Polynomial.derivative_map] at hsep

theorem residue_boundaryQuartic_root_has_unique_hensel_lift
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (C D : R) (y : ResidueField R) (hD : residue R D ≠ 0)
    (hy : (boundaryQuartic (residue R C) (residue R D)).eval y = 0) :
    ∃! a : R, (integralBoundaryQuartic C D).IsRoot a ∧ residue R a = y := by
  apply residue_simple_root_has_unique_lift
      (integralBoundaryQuartic C D) (integralBoundaryQuartic_monic C D) y
  · simpa [integralBoundaryQuartic_map_residue] using hy
  · exact residue_boundaryQuartic_root_is_simple C D y hD hy

theorem residue_boundaryQuartic_root_lift_with_unit_derivative
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (C D : R) (y : ResidueField R) (hD : residue R D ≠ 0)
    (hy : (boundaryQuartic (residue R C) (residue R D)).eval y = 0) :
    ∃! a : R,
      (integralBoundaryQuartic C D).IsRoot a ∧ residue R a = y ∧
        IsUnit ((integralBoundaryQuartic C D).derivative.eval a) := by
  let E := residue_boundaryQuartic_root_has_unique_hensel_lift C D y hD hy
  obtain ⟨a, ha, hua⟩ := E
  have hunit : IsUnit ((integralBoundaryQuartic C D).derivative.eval a) :=
    derivative_isUnit_of_residue_simple (integralBoundaryQuartic C D) y
      (residue_boundaryQuartic_root_is_simple C D y hD hy) a ha.2
  refine ⟨a, ⟨ha.1, ha.2, hunit⟩, ?_⟩
  intro b hb
  exact hua b ⟨hb.1, hb.2.1⟩

theorem residue_boundaryAdditive_root_is_simple
    {R : Type*} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0) (y : ResidueField R) :
    (((integralBoundaryAdditivePolynomial s A).derivative.map (residue R)).eval y) ≠ 0 := by
  rw [← Polynomial.derivative_map,
    integralBoundaryAdditivePolynomial_map_residue,
    boundaryAdditivePolynomial_derivative_char_three]
  simpa using pow_ne_zero 2 hA

theorem residue_boundaryAdditive_root_has_unique_hensel_lift
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0) (y : ResidueField R)
    (hy : boundaryAdditiveEquation (residue R s) (residue R A) y = 0) :
    ∃! a : R,
      (integralBoundaryAdditivePolynomial s A).IsRoot a ∧ residue R a = y := by
  apply residue_simple_root_has_unique_lift
      (integralBoundaryAdditivePolynomial s A)
      (integralBoundaryAdditivePolynomial_monic s A) y
  · rw [integralBoundaryAdditivePolynomial_map_residue,
      boundaryAdditivePolynomial_eval]
    exact hy
  · exact residue_boundaryAdditive_root_is_simple s A hA y

structure BoundaryAdditiveHenselLifts
    (R : Type*) [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R)
    (P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)) where
  liftRoot : TwistPlane → R
  isRoot : ∀ x, (integralBoundaryAdditivePolynomial s A).IsRoot (liftRoot x)
  residue_liftRoot : ∀ x, residue R (liftRoot x) = P.root x
  liftRoot_unique : ∀ x a,
    (integralBoundaryAdditivePolynomial s A).IsRoot a →
      residue R a = P.root x → a = liftRoot x
  derivative_isUnit : ∀ x,
    IsUnit ((integralBoundaryAdditivePolynomial s A).derivative.eval (liftRoot x))

noncomputable def boundaryAdditiveHenselLifts
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0)
    (P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)) :
    BoundaryAdditiveHenselLifts R s A P := by
  let E : ∀ x : TwistPlane, ∃! a : R,
      (integralBoundaryAdditivePolynomial s A).IsRoot a ∧ residue R a = P.root x :=
    fun x ↦ residue_boundaryAdditive_root_has_unique_hensel_lift
      s A hA (P.root x) (P.root_equation x)
  let root : TwistPlane → R := fun x ↦ Classical.choose (E x).exists
  have hroot (x : TwistPlane) :
      (integralBoundaryAdditivePolynomial s A).IsRoot (root x) ∧
        residue R (root x) = P.root x := Classical.choose_spec (E x).exists
  refine
    { liftRoot := root
      isRoot := fun x ↦ (hroot x).1
      residue_liftRoot := fun x ↦ (hroot x).2
      liftRoot_unique := ?_
      derivative_isUnit := ?_ }
  · intro x a ha hres
    exact (E x).unique ⟨ha, hres⟩ (hroot x)
  · intro x
    exact derivative_isUnit_of_residue_simple
      (integralBoundaryAdditivePolynomial s A) (P.root x)
      (residue_boundaryAdditive_root_is_simple s A hA (P.root x))
      (root x) (hroot x).2

theorem BoundaryAdditiveHenselLifts.liftRoot_injective
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P) :
    Function.Injective D.liftRoot := by
  intro x y hxy
  apply P.root_injective
  rw [← D.residue_liftRoot x, ← D.residue_liftRoot y, hxy]

theorem BoundaryAdditiveHenselLifts.liftRoot_zero
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P) :
    D.liftRoot 0 = 0 := by
  symm
  apply D.liftRoot_unique 0 0
  · simp [integralBoundaryAdditivePolynomial, Polynomial.IsRoot]
  · simp [P.root_zero]

theorem BoundaryAdditiveHenselLifts.liftRoot_ne_zero
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P) {x : TwistPlane} (hx : x ≠ 0) :
    D.liftRoot x ≠ 0 := by
  intro hzero
  apply hx
  apply D.liftRoot_injective
  rw [D.liftRoot_zero, hzero]

theorem integralBoundaryAdditivePolynomial_natDegree
    {R : Type*} [CommRing R] [Nontrivial R] (s A : R) :
    (integralBoundaryAdditivePolynomial s A).natDegree = 9 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  ·
    have h3 : (Polynomial.C (s ^ 3) * Polynomial.X ^ 3).natDegree ≤ 3 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_pow_le 3)
    have h1 : (Polynomial.C (A ^ 2) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hsum :
        (Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (A ^ 2) * Polynomial.X).natDegree ≤ 9 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (h3.trans (by norm_num)) (h1.trans (by norm_num)))
    have htotal :
        (Polynomial.X ^ 9 +
          (Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
            Polynomial.C (A ^ 2) * Polynomial.X)).natDegree ≤ 9 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le 9) hsum)
    simpa [integralBoundaryAdditivePolynomial, add_assoc] using htotal
  ·
    change
      (Polynomial.X ^ 9 + Polynomial.C (s ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (A ^ 2) * Polynomial.X).coeff 9 ≠ 0
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X]
    norm_num

noncomputable def BoundaryAdditiveHenselLifts.fieldRootSet
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) : Finset L := by
  classical
  exact Finset.univ.image (fun x ↦ i (D.liftRoot x))

theorem BoundaryAdditiveHenselLifts.card_fieldRootSet
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    (D.fieldRootSet i).card = 9 := by
  classical
  rw [BoundaryAdditiveHenselLifts.fieldRootSet,
    Finset.card_image_iff.mpr (by
      intro x hx y hy hxy
      exact D.liftRoot_injective (hi hxy))]
  exact twistPlane_card

theorem BoundaryAdditiveHenselLifts.fieldRoot_isRoot
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (x : TwistPlane) :
    ((integralBoundaryAdditivePolynomial s A).map i).IsRoot (i (D.liftRoot x)) := by
  exact (D.isRoot x).map

theorem BoundaryAdditiveHenselLifts.fieldDerivative_ne_zero
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (x : TwistPlane) :
    (((integralBoundaryAdditivePolynomial s A).map i).derivative.eval
      (i (D.liftRoot x))) ≠ 0 := by
  rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
  exact (D.derivative_isUnit x).map i |>.ne_zero

theorem BoundaryAdditiveHenselLifts.field_roots_eq
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryAdditivePolynomial s A).map i).roots =
      (D.fieldRootSet i).val := by
  classical
  let f := (integralBoundaryAdditivePolynomial s A).map i
  have hfmonic : f.Monic := (integralBoundaryAdditivePolynomial_monic s A).map i
  have hf : f ≠ 0 := hfmonic.ne_zero
  refine Polynomial.roots_eq_of_degree_le_card_of_ne_zero ?_ ?_ hf
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact D.fieldRoot_isRoot i x
  · have hdeg : f.natDegree = 9 := by
      rw [(integralBoundaryAdditivePolynomial_monic s A).natDegree_map i]
      exact integralBoundaryAdditivePolynomial_natDegree s A
    rw [Polynomial.degree_eq_natDegree hf, hdeg]
    have hcard : (D.fieldRootSet i).card = 9 := D.card_fieldRootSet i hi
    exact_mod_cast hcard.ge

theorem BoundaryAdditiveHenselLifts.additivePolynomial_splits
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryAdditivePolynomial s A).map i).Splits := by
  rw [Polynomial.splits_iff_card_roots, D.field_roots_eq i hi]
  change (D.fieldRootSet i).card =
    ((integralBoundaryAdditivePolynomial s A).map i).natDegree
  rw [D.card_fieldRootSet i hi]
  rw [(integralBoundaryAdditivePolynomial_monic s A).natDegree_map i]
  exact (integralBoundaryAdditivePolynomial_natDegree s A).symm

theorem BoundaryAdditiveHenselLifts.octicPolynomial_splits
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryOctic s A).map i).Splits := by
  have h := D.additivePolynomial_splits i hi
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic,
    Polynomial.map_mul, Polynomial.map_X] at h
  exact Polynomial.splits_X_mul.mp h

theorem BoundaryAdditiveHenselLifts.additivePolynomial_separable
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryAdditivePolynomial s A).map i).Separable := by
  have hsplits := D.additivePolynomial_splits i hi
  apply (Polynomial.nodup_roots_iff_of_splits
    ((integralBoundaryAdditivePolynomial_monic s A).map i |>.ne_zero) hsplits).mp
  rw [D.field_roots_eq i hi]
  exact (D.fieldRootSet i).nodup

theorem BoundaryAdditiveHenselLifts.octicPolynomial_separable
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    ((integralBoundaryOctic s A).map i).Separable := by
  have h := D.additivePolynomial_separable i hi
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic,
    Polynomial.map_mul, Polynomial.map_X] at h
  exact h.of_mul_right

theorem BoundaryAdditiveHenselLifts.nonzero_fieldRoot_is_octicRoot
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    {s A : R}
    {P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A)}
    (D : BoundaryAdditiveHenselLifts R s A P)
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i)
    {x : TwistPlane} (hx : x ≠ 0) :
    ((integralBoundaryOctic s A).map i).IsRoot (i (D.liftRoot x)) := by
  have h := D.fieldRoot_isRoot i x
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.IsRoot,
    Polynomial.eval_mul, Polynomial.eval_X] at h
  have hnonzero : i (D.liftRoot x) ≠ 0 := by
    simpa using hi.ne (D.liftRoot_ne_zero hx)
  exact (mul_eq_zero.mp h).resolve_left hnonzero

theorem four_dvd_ramification_times_boundary_conductor
    (D : TameNormPullbackData) : 4 ∣ D.e * D.m := by
  exact ⟨D.b, (tame_boundary_integer D).symm⟩

theorem actual_boundary_tame_splitting_core
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    [CharP (ResidueField R) 3]
    (s A : R) (hA : residue R A ≠ 0)
    (P : BoundaryLeadingRootPlane (ResidueField R) (residue R s) (residue R A))
    {L : Type*} [Field L] (i : R →+* L) (hi : Function.Injective i) :
    let D := boundaryAdditiveHenselLifts s A hA P
    (D.fieldRootSet i).card = 9 ∧
      ((integralBoundaryAdditivePolynomial s A).map i).roots =
        (D.fieldRootSet i).val ∧
      ((integralBoundaryAdditivePolynomial s A).map i).Separable ∧
      ((integralBoundaryOctic s A).map i).Splits ∧
      ((integralBoundaryOctic s A).map i).Separable ∧
      ∀ x : TwistPlane, x ≠ 0 →
        ((integralBoundaryOctic s A).map i).IsRoot (i (D.liftRoot x)) := by
  let D := boundaryAdditiveHenselLifts s A hA P
  exact ⟨D.card_fieldRootSet i hi, D.field_roots_eq i hi,
    D.additivePolynomial_separable i hi, D.octicPolynomial_splits i hi,
    D.octicPolynomial_separable i hi,
    fun x hx ↦ D.nonzero_fieldRoot_is_octicRoot i hi hx⟩

end

end GL3LLC.BoundaryTameSplittingCompletion2
