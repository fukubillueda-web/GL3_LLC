import GL3LLC.FourierUniformKummer

/-!
# Restricting a torus character through the signed Kummer cover

The substitution z = −vⁿ on the torus induces the Laurent substitution
of the symbol extension at zero. Transport of the geometric fibers
identifies the local action with Weil restriction.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil LaurentEmbedding

noncomputable section

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

section Restriction

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  (x : Point R) (y : Point S) (f : R →+* S)

variable {F E : Type} [Field F] [Field E]

private def loopAt (u : R →+* F) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Loop x :=
  Loop.transport (path_exists x (geometricPoint u)).some (galoisLoop u g)

private theorem pullLoop_apply (χ : Character x B) (u : S →+* F)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (χ.pull f y).val (loopAt y u g) = χ.val (loopAt x (u.comp f) g) := by
  letI := f.toAlgebra
  let p := (path_exists x (y.over R)).some
  let q := (path_exists y (geometricPoint u)).some
  change χ.val (Loop.transport p (Loop.restrict R y (Loop.transport q (galoisLoop u g)))) = _
  rw [Loop.restrict_transport, restrict_galois, Loop.transport_trans]
  exact Loop.transport_independent χ.val _ _ _

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

omit [TopologicalSpace B] in
private theorem loopAt_inclusion (χ : Loop x →* B) (u : R →+* F) (v : R →+* E)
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

/-- The signed degree-n power map, fixing the affine coordinate. -/
def kummerMap (k : Type) [Field k] (n : ℕ) : Torus k →+* Torus k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (LaurentPolynomial.isUnit_T (R := k[X]) (n : ℤ)).neg.unit

variable {k K : Type} [Field k] [Field K]

theorem puncture_kummer (n : ℕ) (hn : 0 < n) (y : k[X] →+* K) (r : Torus k) :
    (puncture y .zero).comp (kummerMap k n) r =
      embed (symbolParameter K n) (symbolParameter_pos K n hn) (puncture y .zero r) := by
  let f := embed (symbolParameter K n) (symbolParameter_pos K n hn)
  have hT (j : ℤ) : (puncture y .zero).comp (kummerMap k n) (LaurentPolynomial.T j) =
      f (puncture y .zero (LaurentPolynomial.T j)) := by
    rw [RingHom.comp_apply, kummerMap, LaurentPolynomial.eval₂_T]
    change ((Units.map (puncture y .zero).toMonoidHom)
      ((LaurentPolynomial.isUnit_T (R := k[X]) (n : ℤ)).neg.unit ^ j) : K⸨X⸩ˣ).val = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, IsUnit.unit_spec]
    change (puncture y .zero (-LaurentPolynomial.T (n : ℤ))) ^ j = _
    simp only [puncture, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      parameterUnit_val, zpow_natCast, Units.val_pow_eq_pow_val, monomial_pow, map_zpow₀, f,
      embed_X, symbolParameter]
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T j b =>
    rw [map_mul, map_mul, map_mul, hT]
    apply congrArg (· * f (puncture y .zero (LaurentPolynomial.T j)))
    simp only [RingHom.comp_apply, kummerMap, LaurentPolynomial.eval₂_C, puncture, embed_C]

variable [Finite K] [CharP K 3]

/-- The germ of the pulled-back character is its restriction to the
Weil group of the symbol extension. -/
theorem atGerm_kummer (χ : Character (genericPoint (Torus k)) B)
    (n : ℕ) (hn : 0 < n) (hp : ¬ 3 ∣ n) (y : k[X] →+* K) (g : W K⸨X⸩) :
    letI := symbol_separable K n hn hp
    (χ.pull (kummerMap k n) (genericPoint (Torus k))).val (atGerm .zero y g) =
      χ.val (atGerm .zero y (inclusion K⸨X⸩ (SymbolExtension K n hn) g)) := by
  letI := symbol_separable K n hn hp
  have h := pullLoop_apply _ (genericPoint (Torus k)) (kummerMap k n) χ (puncture y .zero) g.val
  refine h.trans ?_
  let E := SymbolExtension K n hn
  let v : Torus k →+* E := (puncture y .zero).comp (kummerMap k n)
  have hv : ∀ r, v r = algebraMap K⸨X⸩ E (puncture y .zero r) := puncture_kummer n hn y
  have hi := loopAt_inclusion (E := E) _ χ.val (puncture y .zero) v hv (show W E from g)
  exact hi

end
end GL3LLC.Fourier.Geometry
