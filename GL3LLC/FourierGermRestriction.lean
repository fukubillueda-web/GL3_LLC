import GL3LLC.FourierSourceFamily

/-!
# Restriction of fixed local packets

On a constant section of the affine line, extension of the constants
restricts the arithmetic action along the Weil inclusion. Traces remove
the change of paths, and the norm determines the Frobenius exponent.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Geometry

open AffineEtale LocalWeil LaurentConstants

section Restriction

variable {R : Type} [CommRing R] {x y : Point R}

private theorem trace_transport {n : ℕ} (ρ : Loop x →* Matrix (Fin n) (Fin n) ℂ)
    (p q : AffineEtale.Path x y) (g : Loop y) :
    Matrix.trace (ρ (Loop.transport p g)) = Matrix.trace (ρ (Loop.transport q g)) := by
  let h : Loop x := p.trans q.symm
  have eq : Loop.transport q g = h * Loop.transport p g * h⁻¹ := by
    apply AffineEtale.Path.ext
    intro A b
    simp only [Loop.mul_app, Loop.inv_app, h, Loop.transport, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      AffineEtale.Path.trans, AffineEtale.Path.symm, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [eq, map_mul, Matrix.trace_mul_comm (ρ _), ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

variable [IsDomain R] {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

private theorem trace_inclusion {n : ℕ} (ρ : Loop x →* Matrix (Fin n) (Fin n) ℂ)
    (u : R →+* F) (v : R →+* E)
    (h : ∀ r, v r = algebraMap F E (u r)) (g : W E) :
    Matrix.trace (ρ (Loop.transport (path_exists x (geometricPoint v)).some
      (galoisLoop v g.val))) =
      Matrix.trace (ρ (Loop.transport (path_exists x (geometricPoint u)).some
        (galoisLoop u (inclusion F E g).val))) := by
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
  rw [← hp, Loop.transport_trans]
  exact trace_transport ρ _ _ _

end Restriction

variable {k K : Type} [Field k] [Field K] {ι : ℂ ≃+* PadicAlgCl 2}

private theorem puncture_comp (f : k →+* K) (y : k[X] →+* k) (r : Torus k) :
    puncture (f.comp y) .zero r = WittLift.map f (puncture y .zero r) := by
  have hp : WittLift.map f (parameterUnit k) = (parameterUnit K : K⸨X⸩) := by
    rw [parameterUnit_val, map_single, map_one, parameterUnit_val]
  induction r using LaurentPolynomial.induction_on' with
  | add p q ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | C_mul_T n b =>
    simp only [puncture, map_mul, LaurentPolynomial.eval₂_C, RingHom.comp_apply,
      HahnSeries.C_apply, map_single, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      map_zpow₀, hp]

private theorem degree_id : constDegree (RingHom.id k) = 1 := by
  change constDegree (algebraMap k k) = 1
  rw [constDegree_algebraMap, Module.finrank_self]

variable [Finite k] [Finite K]

private theorem order_inclusion (f : k →+* K) (g : W (Extension f)) :
    unitOrder k⸨X⸩ (recMap k⸨X⸩ (inclusion k⸨X⸩ (Extension f) g)) =
      (constDegree f : ℤ) * unitOrder (Extension f) (recMap (Extension f) g) := by
  apply WithTop.coe_eq_coe.mp
  rw [← ord_coe_eq_unitOrder, recMap_inclusion, coe_normUnits, norm_apply,
    ord_norm, Extension.residue, ord_coe_eq_unitOrder, ← WithTop.coe_nsmul, nsmul_eq_mul]

variable [CharP k 3]

/-- The fixed packet over each extension has the trace of the packet
over k restricted to the corresponding unramified Weil subgroup. -/
def Compatible (T : Fixed k) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (f : k →+* K) (g : W K⸨X⸩),
    Germ.tr (T K f) g =
      Germ.tr (T k (RingHom.id k)) (inclusion k⸨X⸩ (Extension f) g)

theorem compatible_spread (T : Fixed k) (h : Realized ι .zero (spread T)) :
    Compatible T := by
  obtain ⟨H,hH⟩ := h
  intro K _ _ _ f g
  let y := Polynomial.evalRingHom (0 : k)
  have hy : y.comp Polynomial.C = RingHom.id k := by ext; exact Polynomial.eval_C
  have hf : (f.comp y).comp Polynomial.C = f := by
    rw [RingHom.comp_assoc, hy, RingHom.comp_id]
  have h₁ := hH K (f.comp y) g
  have h₂ := hH k y (inclusion k⸨X⸩ (Extension f) g)
  rw [spread, hf] at h₁
  rw [spread, hy, degree_id, pow_one, order_inclusion, zpow_mul, zpow_natCast] at h₂
  rw [h₁, h₂]
  apply congrArg (_ * ·)
  exact trace_inclusion (E := Extension f) H.ρ (puncture y .zero)
    (puncture (f.comp y) .zero) (puncture_comp f y) (show W (Extension f) from g)

/-- A character pulled back by the norm preserves compatibility. -/
theorem Compatible.tensor {T : Fixed k} (ht : Compatible T)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    Compatible (fun K _ _ _ f => (T K f).map (Piece.tensor (baseChange f ν))) := by
  intro K _ _ _ f g
  rw [Germ.tr_tensor, Germ.tr_tensor, ht K f g, baseChange_id, recMap_inclusion,
    baseChange_apply]
  rfl

/-- The inverse Gaussian line also restricts along every constant extension. -/
theorem Compatible.gaussian {T : Fixed k} (ht : Compatible T) :
    Compatible (fun K _ _ _ f => (T K f).map (Piece.tensor (inverse_Q K).choose)) := by
  intro K _ _ _ f g
  rw [Germ.tr_tensor, Germ.tr_tensor, ht K f g, ← lift_apply, ← lift_apply,
    (inverse_Q K).choose_spec.1, (inverse_Q k).choose_spec.1,
    MonoidHom.inv_apply, MonoidHom.inv_apply, Q_degree f, Q_degree (RingHom.id k),
    degree_id, pow_one, order_inclusion, zpow_mul, zpow_natCast]
  rfl

end GL3LLC.Fourier.Geometry
