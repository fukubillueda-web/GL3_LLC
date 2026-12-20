import GL3LLC.AllAutomorphicClasses
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Smooth normalized induction and its irreducible quotients

The relation `P i p` specifies the parabolic elements with diagonal data
`i`. The action `σ i` includes the normalizing modulus factor. Inducing
functions satisfy left covariance and are fixed on the right by an open
subgroup. Twisting these functions by the determinant character transports
the quotient map as well as the action on the inducing space.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type}
  (P : ι → Group3 F → Prop) (σ : ι → Module.End ℂ V)

/-- The space of smooth functions transforming on the left by `σ`. -/
def indSpace : Submodule ℂ (Group3 F → V) where
  carrier := {f | (∀ i p, P i p → ∀ g, f (p * g) = σ i (f g)) ∧
    ∃ H : Subgroup (Group3 F), IsOpen (H : Set (Group3 F)) ∧
      ∀ h ∈ H, ∀ g, f (g * h) = f g}
  zero_mem' := ⟨by simp, ⊤, isOpen_univ, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, H, ho, hH⟩ ⟨hk, K, ko, hK⟩
    refine ⟨?_, H ⊓ K, ho.inter ko, ?_⟩
    · intro i p hp g
      rw [Pi.add_apply, Pi.add_apply, hf i p hp, hk i p hp, map_add]
    · intro h hh g
      rw [Pi.add_apply, Pi.add_apply, hH h hh.1, hK h hh.2]
  smul_mem' := by
    rintro c f ⟨hf, H, ho, hH⟩
    refine ⟨?_, H, ho, ?_⟩
    · intro i p hp g
      rw [Pi.smul_apply, Pi.smul_apply, hf i p hp, map_smul]
    · intro h hh g
      rw [Pi.smul_apply, Pi.smul_apply, hH h hh]

private theorem translate_mem (g : Group3 F) (f : indSpace P σ) :
    (fun x => f.val (x * g)) ∈ indSpace P σ := by
  obtain ⟨hf, H, ho, hH⟩ := f.property
  refine ⟨fun i p hp x => ?_, H.comap (MulAut.conj g⁻¹).toMonoidHom, ?_, ?_⟩
  · simp only [mul_assoc, hf i p hp]
  · apply ho.preimage
    change Continuous (fun y => g⁻¹ * y * g⁻¹⁻¹)
    fun_prop
  · intro h hh x
    have he := hH (MulAut.conj g⁻¹ h) hh (x * g)
    simpa only [MulAut.conj_apply, inv_inv, ← mul_assoc, mul_inv_cancel_right] using he

/-- Right translation on the inducing space. -/
def indRep : Representation ℂ (Group3 F) (indSpace P σ) where
  toFun g :=
    { toFun := fun f => ⟨_, translate_mem P σ g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' := fun g h => LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

@[simp] theorem indRep_apply (g : Group3 F) (f : indSpace P σ) (x : Group3 F) :
    (indRep P σ g f).val x = f.val (x * g) := rfl

/-- The given isomorphism class is realized by an irreducible quotient
of the smooth induction. -/
def IndQuotient (a : IrrClass F) : Prop :=
  ∃ A : Irr F, A.cls = a ∧ ∃ q : indSpace P σ →ₗ[ℂ] A.space, Function.Surjective q ∧
    ∀ g f, q (indRep P σ g f) = A.rep g (q f)

variable {P σ} {a : IrrClass F}

/-- Scalar action on the inducing data descends to every quotient. -/
theorem IndQuotient.scalar (h : IndQuotient P σ a) (ω : ContinuousQuasiChar F)
    (hω : ∀ t : Fˣ, ∃ i, P i (Units.map (algebraMap F (Mat F)).toMonoidHom t) ∧
      ∀ v, σ i v = (ω t : ℂ) • v) : a.Scalar ω := by
  obtain ⟨A, rfl, q, hq, he⟩ := h
  rw [Irr.scalar_cls]
  intro t v
  obtain ⟨i, hi, hσ⟩ := hω t
  obtain ⟨f, rfl⟩ := hq v
  rw [← he, ← map_smul]
  apply congrArg q
  apply Subtype.ext
  funext g
  let z := Units.map (algebraMap F (Mat F)).toMonoidHom t
  have hc : g * z = z * g := Units.ext (Algebra.commutes (t : F) g.val).symm
  change f.val (g * z) = (ω t : ℂ) • f.val g
  rw [hc, f.property.1 i z hi, hσ]

section Twist

variable (ν : ContinuousQuasiChar F) {τ : ι → Module.End ℂ W} (T : V ≃ₗ[ℂ] W)
  (ht : ∀ i p, P i p → ∀ v, τ i (T v) =
    (ν (Matrix.GeneralLinearGroup.det p) : ℂ) • T (σ i v))

include ht in
private theorem twist_mem (f : indSpace P σ) :
    (fun g => (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • T (f.val g)) ∈ indSpace P τ := by
  obtain ⟨hf, H, ho, hH⟩ := f.property
  let χ := canonicalLocalQuasiCharData F ν
  let K : Subgroup (Group3 F) :=
    (unitFiltration F χ.conductor).comap Matrix.GeneralLinearGroup.det
  have ko : IsOpen (K : Set (Group3 F)) :=
    (unitFiltration_isOpen F _).preimage Matrix.GeneralLinearGroup.continuous_det
  refine ⟨?_, H ⊓ K, ho.inter ko, ?_⟩
  · intro i p hp g
    simp only [map_mul, Units.val_mul, hf i p hp, map_smul, ht i p hp, mul_smul]
    exact smul_comm _ _ _
  · intro h hh g
    have hν : ν (Matrix.GeneralLinearGroup.det h) = 1 := χ.isConductor.trivial _ hh.2
    simp only [map_mul, hν, mul_one, hH h hh.1]

private def twistMap : indSpace P σ →ₗ[ℂ] indSpace P τ where
  toFun f := ⟨_, twist_mem ν T ht f⟩
  map_add' f k := by
    apply Subtype.ext
    funext g
    exact (congrArg ((ν (Matrix.GeneralLinearGroup.det g) : ℂ) • ·)
      (T.map_add (f.val g) (k.val g))).trans (smul_add _ _ _)
  map_smul' c f := by
    apply Subtype.ext
    funext g
    exact (congrArg ((ν (Matrix.GeneralLinearGroup.det g) : ℂ) • ·)
      (T.map_smul c (f.val g))).trans (smul_comm _ _ _)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include ht in
private theorem inverse_twist (i : ι) (p : Group3 F) (hp : P i p) (w : W) :
    σ i (T.symm w) = (ν⁻¹ (Matrix.GeneralLinearGroup.det p) : ℂ) • T.symm (τ i w) := by
  apply T.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  have he := ht i p hp (T.symm w)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [he]
  simp [smul_smul, Units.ne_zero]

/-- Multiplying by the determinant character and transporting values by
`T` identifies the two inducing spaces. -/
def indTwistEquiv : indSpace P σ ≃ₗ[ℂ] indSpace P τ where
  toLinearMap := twistMap ν T ht
  invFun := twistMap ν⁻¹ T.symm (inverse_twist ν T ht)
  left_inv f := by
    apply Subtype.ext
    funext g
    change (ν⁻¹ (Matrix.GeneralLinearGroup.det g) : ℂ) •
      T.symm ((ν (Matrix.GeneralLinearGroup.det g) : ℂ) • T (f.val g)) = f.val g
    simp [smul_smul, Units.ne_zero]
  right_inv f := by
    apply Subtype.ext
    funext g
    change (ν (Matrix.GeneralLinearGroup.det g) : ℂ) •
      T ((ν⁻¹ (Matrix.GeneralLinearGroup.det g) : ℂ) • T.symm (f.val g)) = f.val g
    simp [smul_smul, Units.ne_zero]

theorem indTwistEquiv_apply (f : indSpace P σ) (g : Group3 F) :
    (indTwistEquiv ν T ht f).val g =
      (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • T (f.val g) := rfl

theorem indTwistEquiv_translate (g : Group3 F) (f : indSpace P σ) :
    indRep P τ g (indTwistEquiv ν T ht f) =
      (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • indTwistEquiv ν T ht (indRep P σ g f) := by
  apply Subtype.ext
  funext x
  change (indRep P τ g (indTwistEquiv ν T ht f)).val x =
    (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • (indTwistEquiv ν T ht (indRep P σ g f)).val x
  rw [indRep_apply, indTwistEquiv_apply, indTwistEquiv_apply, indRep_apply,
    map_mul, map_mul, Units.val_mul, mul_smul, smul_comm]

end Twist

/-- Determinant twisting carries the quotient onto the twisted irreducible
representation with the specified change of inducing data. -/
theorem IndQuotient.twist (h : IndQuotient P σ a) (ν : ContinuousQuasiChar F)
    {τ : ι → Module.End ℂ W} (T : V ≃ₗ[ℂ] W)
    (ht : ∀ i p, P i p → ∀ v, τ i (T v) =
      (ν (Matrix.GeneralLinearGroup.det p) : ℂ) • T (σ i v)) :
    IndQuotient P τ (a.twist ν) := by
  obtain ⟨A, rfl, q, hq, he⟩ := h
  let L := indTwistEquiv ν T ht
  refine ⟨A.twist ν, A.cls_twist ν, q.comp L.symm.toLinearMap,
    hq.comp L.symm.surjective, ?_⟩
  intro g f
  obtain ⟨k, rfl⟩ := L.surjective f
  change q (L.symm (indRep P τ g (L k))) =
    GodementJacquet.twist F A.rep ν g (q (L.symm (L k)))
  have hL : indRep P τ g (L k) =
      (ν (Matrix.GeneralLinearGroup.det g) : ℂ) • L (indRep P σ g k) :=
    indTwistEquiv_translate ν T ht g k
  rw [hL, map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    map_smul, he, GodementJacquet.twist_apply]

end
end GL3LLC.Full
