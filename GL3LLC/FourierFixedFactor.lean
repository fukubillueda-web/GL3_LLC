import GL3LLC.FourierSecondSpecialization

/-!
# Removing a fixed factor from the second determinant

A rational point of the comparison open supplies the second determinant
line on a constant section. Taking the quotient there isolates a factor
which depends only on the coefficient embedding. The resulting line
can therefore be cancelled on the whole affine parameter space.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.AffineEtale.WeilLine

open Polynomial

variable {k : Type} [Field k] {B : Type*} [CommGroup B] [TopologicalSpace B]

theorem freeze_coeff {K : Type} [Field K] (z : k) (y : k[X] →+* K) :
    (y.comp (C.comp (evalRingHom z))).comp C = y.comp C := by
  ext a
  simp

/-- Pullback of a Weil line by the constant endomorphism with value z. -/
theorem freeze {w : Values k B} (h : WeilLine w) (z : k) :
    WeilLine (k := k) (fun K _ _ _ y => w K (y.comp (C.comp (evalRingHom z)))) := by
  obtain ⟨a,χ,hχ⟩ := h
  refine ⟨a, χ.pull (C.comp (evalRingHom z)) _, ?_⟩
  intro K _ _ _ y
  dsimp only
  rw [hχ, freeze_coeff, Character.value_pull]

variable [IsTopologicalGroup B]

/-- If a line is known up to a factor fixed under specialization, its
restriction to one rational section suffices to remove the factor. -/
theorem cancel_section {w v : Values k B} (z : k)
    (hv : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y t : k[X] →+* K),
      y.comp C = t.comp C → v K y = v K t)
    (h : WeilLine (k := k) (fun K _ _ _ y => w K y * v K y))
    (hz : WeilLine (k := k) (fun K _ _ _ y => w K (y.comp (C.comp (evalRingHom z))))) :
    WeilLine w := by
  apply (h.mul ((h.freeze z).mul hz.inv).inv).congr
  intro K _ _ _ y
  rw [hv K _ y (freeze_coeff z y), mul_inv_cancel_comm, mul_inv_cancel_right]

end GL3LLC.AffineEtale.WeilLine

namespace GL3LLC.Fourier.Deformation

open AffineEtale

variable {k : Type} [Field k] [Finite k] [CharP k 3] (D : Deformation k)
  (ν : ContinuousQuasiChar k⸨X⸩)
  {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  (e : ℂˣ →* B)

/-- On any rational section meeting the open, the second determinant
is the automorphic expression times the twisted scalar parameter. -/
theorem second_freeze (z : k) (hz : D.locus.eval z ≠ 0) :
    WeilLine (k := k) (fun K _ _ _ y =>
      e (D.secondValue ν K (y.comp (Polynomial.C.comp (Polynomial.evalRingHom z))))) := by
  obtain ⟨G,P,u,h⟩ := D.value_comparison ν
  have hν := (WeilLine.constant (k := k) (e (ν (parameterUnit k)))).pow 3
  apply (((D.automorphic_line e ν G P u).mul ((D.scalar_parameter e).mul hν)).freeze z).congr
  intro K _ _ _ y
  let t := y.comp (Polynomial.C.comp (Polynomial.evalRingHom z))
  have ht : t D.locus ≠ 0 := (map_ne_zero_iff (y.comp Polynomial.C)
    (y.comp Polynomial.C).injective).mpr hz
  have hh := (h K t).2.1 ht
  have hd := (D.match_on_open t ht).1
  change e (D.autoValue ν t G P u) * (e (D.line t (parameterUnit K)) *
      (e (ν (parameterUnit k)) ^ LaurentConstants.constDegree (t.comp Polynomial.C)) ^ 3) =
    e (D.secondValue ν K t)
  rw [← hh, weilValue, determinantValue, hd, ContinuousMonoidHom.mul_apply,
    ContinuousMonoidHom.pow_apply, baseChange_parameter, map_div, map_mul, map_pow,
    map_pow, div_mul_cancel]
  rfl

/-- Cancellation does not require injectivity of the coefficient map,
nor any regularity or prescribed form of the fixed factor. -/
theorem cancel_fixed (v : AffineEtale.Values k ℂˣ)
    (hv : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y z : k[X] →+* K),
      y.comp Polynomial.C = z.comp Polynomial.C → v K y = v K z)
    (h : WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y * v K y))) :
    WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)) := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  refine WeilLine.cancel_section (v := fun K _ _ _ y => e (v K y)) z ?_ ?_
    (D.second_freeze ν e z hz)
  · intro K _ _ _ y t he
    exact congrArg e (hv K y t he)
  · apply h.congr
    intro K _ _ _ y
    exact map_mul e _ _

end GL3LLC.Fourier.Deformation
