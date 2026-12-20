import Mathlib.RingTheory.LocalRing.Module

/-!
# Free middle cohomology and change of coefficients over a local ring

In a finite free complex, exactness after residue reduction at the two
neighbors of degree one suffices. The induced maps out of the cokernels
in those degrees are split injections by the local splitting criterion.
This produces a retraction onto degree-one cohomology whose identities
survive every change of coefficients.
-/

namespace GL3LLC.Fourier.MinimalComplex

open LinearMap
open Function (Exact Injective)
open scoped TensorProduct

noncomputable section

variable {R : Type*} [CommRing R]
  {A B C D E : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]

/-- Residue exactness at a single finite free term gives generalized
inverses for both adjacent differentials. -/
theorem split_differentials [IsLocalRing R]
    [Module.Finite R B] [Module.Free R B] [Module.Finite R C] [Module.Free R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g ∘ₗ f = 0)
    (he : Exact (f.lTensor (IsLocalRing.ResidueField R))
      (g.lTensor (IsLocalRing.ResidueField R))) :
    (∃ s : B →ₗ[R] A, f ∘ₗ s ∘ₗ f = f) ∧ (∃ t : C →ₗ[R] B, g ∘ₗ t ∘ₗ g = g) := by
  let q := f.range.mkQ
  let i := f.range.liftQ g (range_le_ker_iff.mpr hfg)
  have hi : i ∘ₗ q = g := Submodule.liftQ_mkQ _ _ _
  let k := IsLocalRing.ResidueField R
  have hinj : Injective (i.lTensor k) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective k (Submodule.mkQ_surjective f.range) y
    change i.lTensor k (q.lTensor k x) = 0 at hy
    rw [← comp_apply, ← lTensor_comp, hi] at hy
    exact (lTensor_exact k f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
      x).mpr ((he x).mp hy)
  obtain ⟨p, hp⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective i).mpr hinj
  haveI : Module.Projective R (B ⧸ f.range) := Module.Projective.of_split i p hp
  have sections := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  constructor
  · obtain ⟨r, hr⟩ := ((Function.Exact.split_tfae (exact_subtype_mkQ f.range) Subtype.val_injective
      (Submodule.mkQ_surjective _)).out 0 1).mp sections
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict r
      (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    refine ⟨s, LinearMap.ext fun x => ?_⟩
    have e : f.rangeRestrict (s (f x)) = f.rangeRestrict x :=
      (LinearMap.congr_fun hs (f x)).trans (LinearMap.congr_fun hr (f.rangeRestrict x))
    exact congrArg Subtype.val e
  · obtain ⟨j, hj⟩ := sections
    refine ⟨j ∘ₗ p, ?_⟩
    rw [← hi]
    simp only [comp_assoc]
    rw [← comp_assoc _ j q, hj, id_comp, ← comp_assoc q i p, hp, id_comp]

/-- Cycles modulo boundaries at the middle term of `B → C → D`. -/
abbrev H1 (f : B →ₗ[R] C) (g : C →ₗ[R] D) :=
  (ker g) ⧸ (range f).comap (ker g).subtype

/-- Class of a cycle. -/
def cycleClass (f : B →ₗ[R] C) (g : C →ₗ[R] D) (x : C) (hx : g x = 0) : H1 f g :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- Contractions on the two differentials adjacent to degree one. -/
structure Splitting (f : B →ₗ[R] C) (g : C →ₗ[R] D) where
  s : C →ₗ[R] B
  t : D →ₗ[R] C
  zero : g ∘ₗ f = 0
  left : f ∘ₗ s ∘ₗ f = f
  right : g ∘ₗ t ∘ₗ g = g

namespace Splitting

variable {f : B →ₗ[R] C} {g : C →ₗ[R] D} (h : Splitting f g)

/-- Projection to cycles, followed by quotienting by boundaries. -/
def proj : C →ₗ[R] H1 f g :=
  ((range f).comap (ker g).subtype).mkQ ∘ₗ
    (LinearMap.id - h.t ∘ₗ g).codRestrict (ker g) (by
      intro x
      change g (x - h.t (g x)) = 0
      rw [map_sub, show g (h.t (g x)) = g x from LinearMap.congr_fun h.right x, sub_self])

/-- Choose a representative by removing the boundary component. -/
def incl : H1 f g →ₗ[R] C :=
  ((range f).comap (ker g).subtype).liftQ
    ((LinearMap.id - f ∘ₗ h.s) ∘ₗ (ker g).subtype) (by
      intro x hx
      obtain ⟨y, hy⟩ := show x.val ∈ range f from hx
      change x.val - f (h.s x.val) = 0
      rw [← hy, show f (h.s (f y)) = f y from LinearMap.congr_fun h.left y, sub_self])

theorem proj_cycle (x : C) (hx : g x = 0) : h.proj x = cycleClass f g x hx := by
  apply congrArg ((range f).comap (ker g).subtype).mkQ
  apply Subtype.ext
  change x - h.t (g x) = x
  rw [hx, map_zero, sub_zero]

theorem proj_boundary (x : B) : h.proj (f x) = 0 := by
  rw [h.proj_cycle _ (LinearMap.congr_fun h.zero x)]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (show f x ∈ range f from ⟨x, rfl⟩)

theorem incl_cycle (x : C) (hx : g x = 0) :
    h.incl (cycleClass f g x hx) = x - f (h.s x) := rfl

theorem proj_incl : h.proj ∘ₗ h.incl = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := ((range f).comap (ker g).subtype).mkQ_surjective z
  change h.proj (x.val - f (h.s x.val)) = cycleClass f g x.val x.property
  rw [map_sub, h.proj_boundary, sub_zero, h.proj_cycle x.val x.property]

theorem incl_proj :
    h.incl ∘ₗ h.proj = (LinearMap.id - f ∘ₗ h.s) ∘ₗ (LinearMap.id - h.t ∘ₗ g) := rfl

include h in
theorem finite [Module.Finite R C] : Module.Finite R (H1 f g) :=
  Module.Finite.of_surjective h.proj
    (Function.HasRightInverse.surjective ⟨h.incl, LinearMap.congr_fun h.proj_incl⟩)

include h in
theorem free [IsLocalRing R] [Module.Free R C] [Module.Finite R C] :
    Module.Free R (H1 f g) := by
  haveI := h.finite
  haveI := Module.Projective.of_split h.incl h.proj h.proj_incl
  exact Module.free_of_flat_of_isLocalRing

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The splitting identities hold after any coefficient change. -/
def change : Splitting (f.baseChange S) (g.baseChange S) where
  s := h.s.baseChange S
  t := h.t.baseChange S
  zero := by rw [← baseChange_comp, h.zero, baseChange_zero]
  left := by rw [← baseChange_comp, ← baseChange_comp, h.left]
  right := by rw [← baseChange_comp, ← baseChange_comp, h.right]

theorem projector_change :
    h.incl.baseChange S ∘ₗ h.proj.baseChange S = (h.change S).incl ∘ₗ (h.change S).proj := by
  rw [← baseChange_comp, h.incl_proj, incl_proj]
  simp only [baseChange_comp, baseChange_sub, baseChange_id]
  rfl

private theorem retract_inverse {U V W : Type*}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (i : U →ₗ[R] W) (p : W →ₗ[R] U) (j : V →ₗ[R] W) (q : W →ₗ[R] V)
    (hpi : p ∘ₗ i = LinearMap.id) (he : j ∘ₗ q = i ∘ₗ p) :
    (p ∘ₗ j) ∘ₗ (q ∘ₗ i) = LinearMap.id := by
  rw [comp_assoc, ← comp_assoc i q j, he, comp_assoc, hpi, comp_id, hpi]

/-- The cohomology comparison for arbitrary coefficient algebras,
including nonflat ones. -/
def comparison :
    (S ⊗[R] H1 f g) ≃ₗ[S] H1 (f.baseChange S) (g.baseChange S) :=
  LinearEquiv.ofLinear ((h.change S).proj ∘ₗ h.incl.baseChange S)
    (h.proj.baseChange S ∘ₗ (h.change S).incl)
    (retract_inverse _ _ _ _ (h.change S).proj_incl (h.projector_change S))
    (retract_inverse _ _ _ _ (by rw [← baseChange_comp, h.proj_incl, baseChange_id])
      (h.projector_change S).symm)

/-- In particular the comparison sends each pure tensor of a cohomology
class to the class of the same tensor of a cycle. -/
theorem comparison_cycle (a : S) (x : C) (hx : g x = 0) :
    h.comparison S (a ⊗ₜ[R] cycleClass f g x hx) =
      cycleClass (f.baseChange S) (g.baseChange S) (a ⊗ₜ[R] x)
        (by rw [baseChange_tmul, hx, TensorProduct.tmul_zero]) := by
  change (h.change S).proj (h.incl.baseChange S (a ⊗ₜ[R] cycleClass f g x hx)) = _
  rw [baseChange_tmul, incl_cycle, TensorProduct.tmul_sub,
    ← baseChange_tmul f, map_sub, proj_boundary, sub_zero]
  exact proj_cycle _ _ _

end Splitting

variable [IsLocalRing R]
  [Module.Finite R B] [Module.Free R B] [Module.Finite R C] [Module.Free R C]
  [Module.Finite R D] [Module.Free R D] [Module.Finite R E] [Module.Free R E]
  (dneg : A →ₗ[R] B) (d₀ : B →ₗ[R] C) (d₁ : C →ₗ[R] D) (d₂ : D →ₗ[R] E)
  (hneg : d₀ ∘ₗ dneg = 0) (h₀ : d₁ ∘ₗ d₀ = 0) (h₁ : d₂ ∘ₗ d₁ = 0)
  (e₀ : Exact (dneg.lTensor (IsLocalRing.ResidueField R)) (d₀.lTensor (IsLocalRing.ResidueField R)))
  (e₂ : Exact (d₁.lTensor (IsLocalRing.ResidueField R)) (d₂.lTensor (IsLocalRing.ResidueField R)))

include hneg h₀ h₁ e₀ e₂

/-- Only the five terms in degrees `-1, 0, 1, 2, 3` of the complex are needed.
Use the zero module for terms outside the support. -/
theorem exists_splitting : Nonempty (Splitting d₀ d₁) := by
  obtain ⟨s, hs⟩ := (split_differentials dneg d₀ hneg e₀).2
  obtain ⟨t, ht⟩ := (split_differentials d₁ d₂ h₁ e₂).1
  exact ⟨⟨s, t, h₀, hs, ht⟩⟩

/-- Degree-one cohomology of a finite free complex concentrated in degree
one after residue reduction is finite free over the original local ring. -/
theorem finite_free : Module.Finite R (H1 d₀ d₁) ∧ Module.Free R (H1 d₀ d₁) := by
  obtain ⟨h⟩ := exists_splitting dneg d₀ d₁ d₂ hneg h₀ h₁ e₀ e₂
  exact ⟨h.finite, h.free⟩

/-- The natural map from the scalar extension of degree-one cohomology to
the degree-one cohomology of the scalar extension is an isomorphism. -/
theorem base_change (S : Type*) [CommRing S] [Algebra R S] :
    ∃ e : (S ⊗[R] H1 d₀ d₁) ≃ₗ[S] H1 (d₀.baseChange S) (d₁.baseChange S),
      ∀ (a : S) (x : C) (hx : d₁ x = 0),
        e (a ⊗ₜ[R] cycleClass d₀ d₁ x hx) =
          cycleClass (d₀.baseChange S) (d₁.baseChange S) (a ⊗ₜ[R] x)
            (by rw [baseChange_tmul, hx, TensorProduct.tmul_zero]) := by
  obtain ⟨h⟩ := exists_splitting dneg d₀ d₁ d₂ hneg h₀ h₁ e₀ e₂
  exact ⟨h.comparison S, h.comparison_cycle S⟩

end

end GL3LLC.Fourier.MinimalComplex
