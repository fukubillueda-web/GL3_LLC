import GL3LLC.FourierTorusLine

/-!
# Pullback along a constant section of the relative torus

Fixing the affine coordinate preserves the torus coordinate at both
punctures. Its effect on a local character is extension of the constant
field by norm, including the unramified scalar.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil LaurentConstants

noncomputable section

namespace Line

section Restriction

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  (x : Point R) (y : Point S) (f : R →+* S)

private def pullLoop : Loop y →* Loop x :=
  letI := f.toAlgebra
  let p := (path_exists x (y.over R)).some
  (Loop.transport p).toMonoidHom.comp (Loop.restrict R y)

omit [IsDomain S] in
private theorem continuous_pullLoop : Continuous (pullLoop x y f) := by
  letI := f.toAlgebra
  let p := (path_exists x (y.over R)).some
  exact (Loop.continuous_transport p).comp (Loop.continuous_restrict R y)

variable {F E : Type} [Field F] [Field E]

private def loopAt (u : R →+* F) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Loop x :=
  Loop.transport (path_exists x (geometricPoint u)).some (galoisLoop u g)

private theorem pullLoop_apply (χ : Loop x →* ℂˣ) (u : S →+* F)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    χ (pullLoop x y f (loopAt y u g)) = χ (loopAt x (u.comp f) g) := by
  letI := f.toAlgebra
  let p := (path_exists x (y.over R)).some
  let q := (path_exists y (geometricPoint u)).some
  change χ (Loop.transport p (Loop.restrict R y (Loop.transport q (galoisLoop u g)))) = _
  rw [Loop.restrict_transport, restrict_galois, Loop.transport_trans]
  exact Loop.transport_independent χ _ _ _

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

private theorem loopAt_inclusion (χ : Loop x →* ℂˣ) (u : R →+* F) (v : R →+* E)
    (h : ∀ r, v r = algebraMap F E (u r)) (g : W E) :
    χ (loopAt x v g.val) = χ (loopAt x u (inclusion F E g).val) := by
  let e : (geometricPoint v).Ω ≃ₐ[R] (geometricPoint u).Ω :=
    { (closureEquiv F E).toRingEquiv with
      commutes' := by
        intro r
        change closureEquiv F E (algebraMap E (AlgebraicClosure E) (v r)) =
          algebraMap F (AlgebraicClosure F) (u r)
        rw [h r, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes] }
  let p := AffineEtale.Path.ofEquiv e
  have hp : Loop.transport p (galoisLoop u (inclusion F E g).val) = galoisLoop v g.val := by
    apply AffineEtale.Path.ext
    intro A b
    apply (p.app A).injective
    change p.app A ((p.app A).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply AlgHom.ext
    intro s
    exact inclusion_apply F E g (b s)
  unfold loopAt
  rw [← hp, Loop.transport_trans]
  exact Loop.transport_independent χ _ _ _

end Restriction

variable {k K : Type} [Field k] [Field K]

/-- Fix the affine parameter at z and leave the Laurent variable free. -/
def freezeRing (z : k) : Torus k →+* Torus k :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp
    (Polynomial.C.comp (Polynomial.evalRingHom z))) (LaurentPolynomial.isUnit_T 1).unit

/-- Pullback of a rank-one system along the section x = z. -/
def freezeAt (L : Line k) (z : k) : Line k where
  α := L.α
  χ := L.χ.comp (pullLoop _ _ (freezeRing z))
  lc := L.lc.comp_continuous (continuous_pullLoop _ _ _)
  finite := L.finite.subset fun _ ⟨_,hg⟩ => ⟨_,hg⟩

def freeze (L : Line k) : Line k := L.freezeAt 0

private theorem puncture_freeze (o : Source) (z : k) (y : k[X] →+* K) (r : Torus k) :
    (puncture y o).comp (freezeRing z) r =
      WittLift.map (y.comp Polynomial.C) (puncture (Polynomial.evalRingHom z) o r) := by
  let f := y.comp Polynomial.C
  have hT (n : ℤ) : (puncture y o).comp (freezeRing z) (LaurentPolynomial.T n) =
      WittLift.map f (puncture (Polynomial.evalRingHom z) o (LaurentPolynomial.T n)) := by
    rw [RingHom.comp_apply,freezeRing,LaurentPolynomial.eval₂_T]
    change ((Units.map (puncture y o).toMonoidHom)
      ((LaurentPolynomial.isUnit_T 1).unit ^ n) : K⸨X⸩ˣ).val = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, IsUnit.unit_spec]
    change (puncture y o (LaurentPolynomial.T 1)) ^ n = _
    simp only [puncture, LaurentPolynomial.eval₂_T, zpow_one, Units.val_zpow_eq_zpow_val,
      map_zpow₀]
    have hp : WittLift.map f (parameterUnit k) = (parameterUnit K : K⸨X⸩) := by
      rw [parameterUnit_val,map_single,map_one,parameterUnit_val]
    cases o
    · rw [hp]
    · rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, hp]
  induction r using LaurentPolynomial.induction_on' with
  | add p q ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | C_mul_T n b =>
    rw [map_mul,map_mul,map_mul,hT]
    apply congrArg (· * WittLift.map f
      (puncture (Polynomial.evalRingHom z) o (LaurentPolynomial.T n)))
    rw [RingHom.comp_apply,freezeRing,LaurentPolynomial.eval₂_C,RingHom.comp_apply]
    simp only [puncture, LaurentPolynomial.eval₂_C, RingHom.comp_apply, HahnSeries.C_apply,
      map_single]

variable [Finite k] [Finite K]

private theorem order_inclusion (f : k →+* K) (g : W (Extension f)) :
    unitOrder k⸨X⸩ (recMap k⸨X⸩ (inclusion k⸨X⸩ (Extension f) g)) =
      (constDegree f : ℤ) * unitOrder (Extension f) (recMap (Extension f) g) := by
  apply WithTop.coe_eq_coe.mp
  rw [← ord_coe_eq_unitOrder, recMap_inclusion, coe_normUnits, norm_apply,
    ord_norm, Extension.residue, ord_coe_eq_unitOrder, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem value_freezeAt (L : Line k) (z : k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    (L.freezeAt z).value o y g =
      L.value o (Polynomial.evalRingHom z)
        (inclusion k⸨X⸩ (Extension (y.comp Polynomial.C)) g) := by
  let f := y.comp Polynomial.C
  have hd : constDegree ((Polynomial.evalRingHom z).comp Polynomial.C) = 1 := by
    have hh : (Polynomial.evalRingHom z).comp Polynomial.C = algebraMap k k := by
      ext b
      simp
    rw [hh, constDegree_algebraMap, Module.finrank_self]
  rw [value,value,hd,pow_one, order_inclusion, zpow_mul, zpow_natCast]
  apply congrArg (_ * ·)
  have h := pullLoop_apply _ (genericPoint (Torus k)) (freezeRing z) L.χ (puncture y o) g.val
  refine h.trans ?_
  let v : Torus k →+* Extension f := (puncture y o).comp (freezeRing z)
  have hv : ∀ r, v r = algebraMap k⸨X⸩ (Extension f) (puncture (Polynomial.evalRingHom z) o r) :=
    puncture_freeze o z y
  have hi := loopAt_inclusion (E := Extension f) _ L.χ (puncture (Polynomial.evalRingHom z) o)
    v hv (show W (Extension f) from g)
  exact hi

theorem realizes_freezeAt (L : Line k) (z : k) (o : Source)
    (χ : ContinuousQuasiChar k⸨X⸩)
    (h : ∀ g, L.value o (Polynomial.evalRingHom z) g = χ (recMap _ g)) :
    (L.freezeAt z).realizes o (fun _ _ _ _ y => baseChange (y.comp Polynomial.C) χ) := by
  intro K _ _ _ y g
  rw [value_freezeAt, h, recMap_inclusion]
  rfl

theorem realizes_freeze (L : Line k) (o : Source) (χ : ContinuousQuasiChar k⸨X⸩)
    (h : ∀ g, L.value o (Deformation.origin k) g = χ (recMap _ g)) :
    L.freeze.realizes o (fun _ _ _ _ y => baseChange (y.comp Polynomial.C) χ) :=
  L.realizes_freezeAt 0 o χ h

end Line

end
end GL3LLC.Fourier.Geometry
