import GL3LLC.FourierFirstFamily
import GL3LLC.FourierGermDeterminant

/-!
# Restricting determinant lines to a constant section

A determinant line can have infinite arithmetic image. Its coefficient
field still stays finite over the 2-adics under inversion, multiplication
and restriction to a fixed point of the affine parameter. The restriction
at either puncture is the norm pullback of the original character there.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil LaurentConstants

noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

namespace DetLine

/-- A finite arithmetic character defines a determinant line. -/
def ofLine (ι : ℂ ≃+* PadicAlgCl 2) (M : Line k) : DetLine ι k where
  α := M.α
  χ := M.χ
  continuous := (M.lc.comp (fun z => ι (z : ℂ))).continuous
  rational := by
    let s := (fun z : ℂˣ => ι (z : ℂ)) '' Set.range M.χ
    haveI : Finite s := M.finite.image _
    refine ⟨IntermediateField.adjoin ℚ_[2] s, ?_, fun g =>
      IntermediateField.subset_adjoin _ s ⟨_,Set.mem_range_self g,rfl⟩⟩
    exact IntermediateField.finiteDimensional_adjoin
      fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral

theorem ofLine_value (ι : ℂ ≃+* PadicAlgCl 2) (M : Line k) (o : Source)
    (y : k[X] →+* K) (g : W K⸨X⸩) :
    (ofLine ι M).value o y g = M.value o y g := rfl

def mul (L M : DetLine ι k) : DetLine ι k where
  α := L.α * M.α
  χ := L.χ * M.χ
  continuous := by
    simp only [MonoidHom.mul_apply, Units.val_mul, map_mul]
    exact L.continuous.mul M.continuous
  rational := by
    obtain ⟨E,hE,h⟩ := L.rational
    obtain ⟨F,hF,h'⟩ := M.rational
    refine ⟨E ⊔ F, IntermediateField.finiteDimensional_sup E F, fun g => ?_⟩
    rw [MonoidHom.mul_apply, Units.val_mul, map_mul]
    exact mul_mem ((le_sup_left : E ≤ E ⊔ F) (h g)) ((le_sup_right : F ≤ E ⊔ F) (h' g))

theorem mul_value (L M : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    (L.mul M).value o y g = L.value o y g * M.value o y g := by
  simp only [value, mul, mul_pow, mul_zpow, MonoidHom.mul_apply]
  exact mul_mul_mul_comm _ _ _ _

def inv (L : DetLine ι k) : DetLine ι k where
  α := L.α⁻¹
  χ := L.χ⁻¹
  continuous := by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    exact L.continuous.inv₀ fun g => (map_ne_zero ι).mpr (L.χ g).ne_zero
  rational := by
    obtain ⟨E,hE,h⟩ := L.rational
    refine ⟨E,hE,fun g => ?_⟩
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_mem (h g)

theorem inv_value (L : DetLine ι k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    L.inv.value o y g = (L.value o y g)⁻¹ := by
  simp only [value, inv, inv_pow, inv_zpow, MonoidHom.inv_apply, mul_inv]

def realizes (L : DetLine ι k) (o : Source) (f : Fourier.Family k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
    L.value o y g = f K y (recMap K⸨X⸩ g)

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

/-- Restrict the affine parameter to z, preserving the torus coordinate. -/
def freezeAt (L : DetLine ι k) (z : k) : DetLine ι k where
  α := L.α
  χ := L.χ.comp (pullLoop _ _ (Line.freezeRing z))
  continuous := L.continuous.comp (continuous_pullLoop _ _ _)
  rational := by
    obtain ⟨E,hE,h⟩ := L.rational
    exact ⟨E,hE,fun g => h _⟩

omit [Finite K] in
private theorem puncture_freeze (o : Source) (z : k) (y : k[X] →+* K) (r : Torus k) :
    (puncture y o).comp (Line.freezeRing z) r =
      WittLift.map (y.comp Polynomial.C) (puncture (Polynomial.evalRingHom z) o r) := by
  let f := y.comp Polynomial.C
  have hT (n : ℤ) : (puncture y o).comp (Line.freezeRing z) (LaurentPolynomial.T n) =
      WittLift.map f (puncture (Polynomial.evalRingHom z) o (LaurentPolynomial.T n)) := by
    rw [RingHom.comp_apply,Line.freezeRing,LaurentPolynomial.eval₂_T]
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
    rw [RingHom.comp_apply,Line.freezeRing,LaurentPolynomial.eval₂_C,RingHom.comp_apply]
    simp only [puncture, LaurentPolynomial.eval₂_C, RingHom.comp_apply, HahnSeries.C_apply,
      map_single]

variable [Finite k]

private theorem order_inclusion (f : k →+* K) (g : W (Extension f)) :
    unitOrder k⸨X⸩ (recMap k⸨X⸩ (inclusion k⸨X⸩ (Extension f) g)) =
      (constDegree f : ℤ) * unitOrder (Extension f) (recMap (Extension f) g) := by
  apply WithTop.coe_eq_coe.mp
  rw [← ord_coe_eq_unitOrder, recMap_inclusion, coe_normUnits, norm_apply,
    ord_norm, Extension.residue, ord_coe_eq_unitOrder, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem value_freezeAt (L : DetLine ι k) (z : k) (o : Source) (y : k[X] →+* K) (g : W K⸨X⸩) :
    (L.freezeAt z).value o y g =
      L.value o (Polynomial.evalRingHom z)
        (inclusion k⸨X⸩ (Extension (y.comp Polynomial.C)) g) := by
  let f := y.comp Polynomial.C
  rw [value,value,degree_eval,pow_one, order_inclusion, zpow_mul, zpow_natCast]
  apply congrArg (_ * ·)
  have h := pullLoop_apply _ (genericPoint (Torus k)) (Line.freezeRing z) L.χ (puncture y o) g.val
  refine h.trans ?_
  let v : Torus k →+* Extension f := (puncture y o).comp (Line.freezeRing z)
  have hv : ∀ r, v r = algebraMap k⸨X⸩ (Extension f) (puncture (Polynomial.evalRingHom z) o r) :=
    puncture_freeze o z y
  have hi := loopAt_inclusion (E := Extension f) _ L.χ (puncture (Polynomial.evalRingHom z) o)
    v hv (show W (Extension f) from g)
  exact hi

theorem realizes_freezeAt (L : DetLine ι k) (z : k) (o : Source)
    (χ : ContinuousQuasiChar k⸨X⸩)
    (h : ∀ g, L.value o (Polynomial.evalRingHom z) g = χ (recMap _ g)) :
    (L.freezeAt z).realizes o (fun _ _ _ _ y => baseChange (y.comp Polynomial.C) χ) := by
  intro K _ _ _ y g
  rw [value_freezeAt, h, recMap_inclusion]
  rfl

end DetLine

end
end GL3LLC.Fourier.Geometry
