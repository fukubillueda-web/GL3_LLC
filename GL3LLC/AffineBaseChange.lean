import GL3LLC.AffineTransport
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Etale.Basic
/-!
# Change of base of affine étale paths

Extension of scalars on covers identifies their geometric fibers.
Restriction of fundamental groups along a morphism is continuous,
preserves path transport and takes geometric Frobenius to geometric
Frobenius over the same finite field.
-/

open TensorProduct
open scoped TensorProduct
namespace GL3LLC.AffineEtale
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def Cover.extend (S : Type) [CommRing S] [Algebra R S] (A : Cover R) : Cover S where
  S := S ⊗[R] A.S

def Point.over (R : Type) [CommRing R] [Algebra R S] (x : Point S) : Point R where
  Ω := x.Ω
  map := x.map.comp (algebraMap R S)

open Algebra.TensorProduct

def extendMap (S : Type) [CommRing S] [Algebra R S] {A B : Cover R}
    (f : A.S →ₐ[R] B.S) : (A.extend S).S →ₐ[S] (B.extend S).S :=
  Algebra.TensorProduct.map (AlgHom.id S S) f

def fiberEquiv (x : Point S) (A : Cover R) :
    Fiber (x.over R) A ≃ Fiber x (A.extend S) := by
  letI : Algebra R x.Ω := (x.map.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S x.Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (A.S →ₐ[R] x.Ω) ≃ (S ⊗[R] A.S →ₐ[S] x.Ω)
  refine ⟨fun a => lift (Algebra.ofId S x.Ω) a (fun _ _ => Commute.all _ _),
     fun b => (b.restrictScalars R).comp includeRight, ?_, ?_⟩
  · intro a
    ext
    simp
  · intro b
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    ext
    simp

theorem fiberEquiv_apply (x : Point S) (A : Cover R) (b : Fiber (x.over R) A)
    (s : S) (a : A.S) :
    fiberEquiv x A b (s ⊗ₜ[R] a) = (x.map s * (show x.Ω from b a)) := by
  rfl

theorem fiberEquiv_symm_apply (x : Point S) (A : Cover R)
    (b : Fiber x (A.extend S)) (a : A.S) :
    (fiberEquiv x A).symm b a = b (1 ⊗ₜ[R] a) := rfl

theorem fiberEquiv_comp (x : Point S) {A B : Cover R} (f : A.S →ₐ[R] B.S)
    (b : Fiber (x.over R) B) :
    fiberEquiv x A (b.comp f) = (fiberEquiv x B b).comp (extendMap S f) := by
  apply (fiberEquiv x A).symm.injective
  rw [Equiv.symm_apply_apply]
  apply AlgHom.ext
  intro a
  rw [fiberEquiv_symm_apply, AlgHom.comp_apply,AlgHom.comp_apply]
  change b (f a) = fiberEquiv x B b (1 ⊗ₜ[R] f a)
  rw [fiberEquiv_apply,map_one,one_mul]

theorem fiberEquiv_symm_comp (x : Point S) {A B : Cover R} (f : A.S →ₐ[R] B.S)
    (b : Fiber x (B.extend S)) :
    (fiberEquiv x A).symm (b.comp (extendMap S f)) =
      ((fiberEquiv x B).symm b).comp f := by
  apply (fiberEquiv x A).injective
  rw [Equiv.apply_symm_apply, fiberEquiv_comp, Equiv.apply_symm_apply]

namespace Path

variable {x y : Point S}

def over (R : Type) [CommRing R] [Algebra R S] (p : Path x y) :
    Path (x.over R) (y.over R) where
  app A := ((fiberEquiv x A).trans (p.app (A.extend S))).trans (fiberEquiv y A).symm
  natural := by
    intro A B f b
    simp only [Equiv.trans_apply, fiberEquiv_comp,p.natural,fiberEquiv_symm_comp]

theorem over_apply (p : Path x y) (A : Cover R) (b : Fiber (x.over R) A) :
    (p.over R).app A b = (fiberEquiv y A).symm (p.app (A.extend S) (fiberEquiv x A b)) := rfl

end Path

namespace Loop

variable {x y : Point S}

def restrict (R : Type) [CommRing R] [Algebra R S] (x : Point S) :
    Loop x →* Loop (x.over R) where
  toFun := Path.over R
  map_one' := Path.ext fun A b => by rw [Path.over_apply,one_app,Equiv.symm_apply_apply,one_app]
  map_mul' g h := Path.ext fun A b => by
    simp only [mul_app,Path.over_apply,Equiv.apply_symm_apply]

theorem restrict_transport (p : Path x y) (g : Loop y) :
    restrict R x (transport p g) = transport (p.over R) (restrict R y g) := by
  apply Path.ext
  intro A b
  simp only [restrict,MonoidHom.coe_mk,OneHom.coe_mk,Path.over_apply,
    transport,MulEquiv.coe_mk,Equiv.coe_fn_mk,Path.trans,Path.symm,Equiv.trans_apply,
    Equiv.apply_symm_apply]
  simp only [Path.over, Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]

theorem continuous_app (x : Point R) (A : Cover R) :
    @Continuous _ _ (topology x) ⊥ (fun g : Loop x => g.app A) :=
  continuous_iInf_dom (i := A) continuous_induced_dom

theorem continuous_restrict (R : Type) [CommRing R] [Algebra R S] (x : Point S) :
    Continuous (restrict R x) := by
  refine continuous_iInf_rng.mpr fun A => continuous_induced_rng.mpr ?_
  letI : TopologicalSpace (Equiv.Perm (Fiber x (A.extend S))) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fiber x (A.extend S))) := ⟨rfl⟩
  letI : TopologicalSpace (Fiber (x.over R) A ≃ Fiber (x.over R) A) := ⊥
  exact Continuous.comp (f := fun g : Loop x => g.app (A.extend S))
    (g := fun e => ((fiberEquiv x A).trans e).trans (fiberEquiv x A).symm)
    continuous_of_discreteTopology (continuous_app x (A.extend S))

end Loop

variable {K : Type} [Field K]

theorem restrict_galois (y : S →+* K) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    Loop.restrict R (geometricPoint y) (galoisLoop y g) =
      galoisLoop (y.comp (algebraMap R S)) g := by
  apply Path.ext
  intro A b
  apply AlgHom.ext
  intro a
  change g (fiberEquiv (geometricPoint y) A b (1 ⊗ₜ[R] a)) = g (b a)
  rw [fiberEquiv_apply,map_one,one_mul]

theorem restrict_frobenius [Finite K] (y : S →+* K) :
    Loop.restrict R (geometricPoint y) (frobenius y) =
      frobenius (y.comp (algebraMap R S)) := by
  exact restrict_galois y _

end
end GL3LLC.AffineEtale
