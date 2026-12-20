import GL3LLC.FourierDiskFrame

/-!
# Integrality of the completed chart at a geometric point

Reduce a chart element modulo the ideal of the special fiber and lift the
resulting polynomial coefficientwise. The error has positive order, and
the polynomial evaluates at an integral disk coordinate.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial

namespace GL3LLC.Fourier.Component

open Quartic

section Integral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem integral_image {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra F K] [ValuativeExtension F K] [Module.Finite F K]
    (j : K →ₐ[F] AlgebraicClosure F) (b : ringOfIntegers K) :
    IsIntegral (ringOfIntegers F) (j b) := by
  letI := ringOfIntegers_isIntegralClosure F K
  apply IsIntegral.map j
  exact (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers K)).mpr ⟨b,rfl⟩

theorem Positive.integral {x : AlgebraicClosure F} (hx : Positive F x) :
    IsIntegral (ringOfIntegers F) x := by
  let K := IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  letI : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral a)
  obtain ⟨v, τ, hK, hv⟩ := BoundaryCompositum.exists_local_structure F K
  let t : K := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have ht := (positive_iff F K K.val t).mp hx
  exact integral_image K.val ⟨t, (ord_nonneg_iff_mem_integer K t).mp ht.le⟩

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

theorem chart_integral [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
    (i : L →ₐ[F] AlgebraicClosure F) (e : Chart L →+* AlgebraicClosure F)
    (he : ∀ b : ringOfIntegers L, e (chartC L b) = i b)
    (hx : IsIntegral (ringOfIntegers F) (e (chartX L)))
    (hs : ∀ r ∈ small L, Positive F (e r)) (r : Chart L) :
    IsIntegral (ringOfIntegers F) (e r) := by
  let f := algebraMap (ringOfIntegers L)[X] (Chart L)
  have hpoly (p : (ringOfIntegers L)[X]) : IsIntegral (ringOfIntegers F) (e (f p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      change IsIntegral _ (e (chartC L b) * e (chartX L) ^ n)
      rw [he]
      exact (integral_image i b).mul (hx.pow n)
  obtain ⟨p,hp⟩ := Polynomial.map_surjective (residueMap L) (residueMap_surjective L)
    (specialFiber L (Ideal.Quotient.mk (small L) r))
  have hm : r - f p ∈ small L := by
    apply Ideal.Quotient.eq.mp
    apply (specialFiber L).injective
    exact hp.symm.trans (specialFiber_poly L p).symm
  have h := (hs _ hm).integral.add (hpoly p)
  rwa [← map_add, sub_add_cancel] at h

end Integral

namespace Frame

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {k : Type} [Field k] [Algebra k⸨X⸩ L] [Finite k]
  [CharP k 3] [ValuativeExtension k⸨X⸩ L] [Module.Finite k⸨X⸩ L]

theorem ev_integral (D : Frame L) (i : L →ₐ[k⸨X⸩] Ω k) (y : D.tube i) (r : Chart L) :
    IsIntegral (ringOfIntegers k⸨X⸩) (D.ev i y r) := by
  obtain ⟨he,hx,hs⟩ := D.ev_spec i y
  apply chart_integral i (D.ev i y) he _ hs r
  rw [hx]
  exact y.property

end Frame

end GL3LLC.Fourier.Component
