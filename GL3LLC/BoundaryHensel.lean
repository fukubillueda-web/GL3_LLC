import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Div

/-!
# The standard Henselian simple-root input

This file isolates the ordinary local-field theorem used when the boundary
argument says that a simple residue root has a unique Hensel lift.  The
GL3-specific residue quartic, separability check, and the identification of
the lifted root with the adapted simple-character parameter remain in the
boundary assembly; they are deliberately not hidden here.

The existence statement below is the standard Henselian local-ring theorem
(`Mathlib.RingTheory.Henselian`, `HenselianLocalRing.is_henselian`).  In the
manuscript this is the cited local-field input behind the sentence in the
proof of `lem:boundary-tame-splitting` (references/GL3_local.tex, around
lines 3460--3468).  Serre, *Local Fields*, GTM 67 (1979), Part I, Ch. II,
§4, Proposition 7 gives the corresponding simple-root lifting result.
-/

namespace GL3LLC.BoundaryHensel

open Polynomial IsLocalRing

theorem simple_root_lift_of_henselian_local
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) (hmonic : f.Monic) (a₀ : R)
    (hroot : f.eval a₀ ∈ maximalIdeal R)
    (hsimple : IsUnit (f.derivative.eval a₀)) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R := by
  exact HenselianLocalRing.is_henselian f hmonic a₀ hroot hsimple

/-! The uniqueness part is elementary once the coefficient ring is local.  It
is proved here rather than hidden in the cited Hensel interface: factor by
one root, compare the quotient at the two residue-class lifts modulo the
maximal ideal, and cancel its resulting unit value. -/
theorem simple_root_lift_unique_of_local
    {R : Type*} [CommRing R] [IsLocalRing R]
    (f : R[X]) (a₀ a b : R)
    (hsimple : IsUnit (f.derivative.eval a₀))
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (ha₀ : a - a₀ ∈ maximalIdeal R)
    (hb₀ : b - a₀ ∈ maximalIdeal R) :
    a = b := by
  have unit_of_sub_mem : ∀ (x y : R), IsUnit y → x - y ∈ maximalIdeal R → IsUnit x := by
    intro x y hy hxy
    rw [← notMem_maximalIdeal]
    intro hx
    apply (notMem_maximalIdeal.mpr hy)
    simpa [sub_sub] using (maximalIdeal R).sub_mem hx hxy
  let q : R[X] := f /ₘ (X - C a)
  have hfactor : (X - C a) * q = f := by
    exact mul_divByMonic_eq_iff_isRoot.mpr ha
  have hderiv : q.eval a = f.derivative.eval a := by
    have h := congrArg (fun p : R[X] => p.eval a) (congrArg derivative hfactor)
    simpa [q, eval_mul, eval_sub, eval_X, eval_C, derivative_mul,
      derivative_X_sub_C] using h
  have hq0_sub : q.eval a₀ - f.derivative.eval a₀ ∈ maximalIdeal R := by
    have hqa0 : q.eval a₀ - q.eval a ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a₀ a q
      have hmem : a₀ - a ∈ maximalIdeal R := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (maximalIdeal R).neg_mem ha₀
      rw [hc]
      exact (maximalIdeal R).mul_mem_right _ hmem
    have hfa0 : f.derivative.eval a - f.derivative.eval a₀ ∈ maximalIdeal R := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a a₀ f.derivative
      rw [hc]
      exact (maximalIdeal R).mul_mem_right _ ha₀
    rw [hderiv] at hqa0
    have heq : q.eval a₀ - f.derivative.eval a₀ =
        (q.eval a₀ - f.derivative.eval a) +
          (f.derivative.eval a - f.derivative.eval a₀) := by ring
    rw [heq]
    exact (maximalIdeal R).add_mem hqa0 hfa0
  have hq0 : IsUnit (q.eval a₀) := by
    apply unit_of_sub_mem (q.eval a₀) (f.derivative.eval a₀) hsimple
    exact hq0_sub
  have hqb_sub : q.eval b - q.eval a₀ ∈ maximalIdeal R := by
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub b a₀ q
    rw [hc]
    exact (maximalIdeal R).mul_mem_right _ hb₀
  have hqb : IsUnit (q.eval b) := unit_of_sub_mem _ _ hq0 hqb_sub
  have hzero : (b - a) * q.eval b = 0 := by
    have h := congrArg (fun p : R[X] => p.eval b) hfactor
    simpa [eval_mul, eval_sub, eval_X, eval_C, hb.eq_zero] using h
  have hzero' : (b - a) * q.eval b = 0 * q.eval b := by simpa using hzero
  have hba : b - a = 0 := hqb.mul_right_cancel hzero'
  exact (sub_eq_zero.mp hba).symm

/-! The combined interface matches the manuscript's cited formulation: the
simple root has exactly one lift in its maximal-ideal residue class. -/
theorem simple_root_lift_existsUnique_of_henselian_local
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) (hmonic : f.Monic) (a₀ : R)
    (hroot : f.eval a₀ ∈ maximalIdeal R)
    (hsimple : IsUnit (f.derivative.eval a₀)) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R := by
  obtain ⟨a, ha, ha₀⟩ :=
    simple_root_lift_of_henselian_local f hmonic a₀ hroot hsimple
  refine ⟨a, ⟨ha, ha₀⟩, ?_⟩
  intro b hb
  exact (simple_root_lift_unique_of_local f a₀ a b hsimple ha hb.1 ha₀ hb.2).symm

end GL3LLC.BoundaryHensel
