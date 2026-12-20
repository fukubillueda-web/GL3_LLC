import Mathlib.RingTheory.Etale.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Étale transport on affine schemes

A geometric fiber is the set of lifts to a finite étale algebra.
An étale path is a natural isomorphism of these fiber functors.
For a finite-field point, the loop induced by inverse Frobenius on
its algebraic closure is the geometric Frobenius. The topology on
the fundamental group tests the permutations of finite covers.
-/

namespace GL3LLC.AffineEtale

noncomputable section

variable (R : Type) [CommRing R]

structure Cover where
  S : Type
  [ring : CommRing S]
  [alg : Algebra R S]
  [finite : Module.Finite R S]
  [etale : Algebra.Etale R S]

attribute [instance] Cover.ring Cover.alg Cover.finite Cover.etale

structure Point where
  Ω : Type
  [field : Field Ω]
  [closed : IsAlgClosed Ω]
  map : R →+* Ω

attribute [instance] Point.field Point.closed

variable {R}

instance Point.algebra (x : Point R) : Algebra R x.Ω := x.map.toAlgebra

abbrev Fiber (x : Point R) (A : Cover R) := A.S →ₐ[R] x.Ω

structure Path (x y : Point R) where
  app : ∀ A : Cover R, Fiber x A ≃ Fiber y A
  natural : ∀ {A B : Cover R} (f : A.S →ₐ[R] B.S) (b : Fiber x B),
    app A (b.comp f) = (app B b).comp f

namespace Path

variable {x y z : Point R}

@[ext] theorem ext {p q : Path x y}
    (h : ∀ A b, p.app A b = q.app A b) : p = q := by
  cases p
  cases q
  congr 1
  exact funext fun A => Equiv.ext (h A)

def refl (x : Point R) : Path x x where
  app _ := Equiv.refl _
  natural _ _ := rfl

def symm (p : Path x y) : Path y x where
  app A := (p.app A).symm
  natural := by
    intro A B f b
    apply (p.app A).injective
    rw [Equiv.apply_symm_apply,p.natural,Equiv.apply_symm_apply]

def trans (p : Path x y) (q : Path y z) : Path x z where
  app A := (p.app A).trans (q.app A)
  natural := by
    intro A B f b
    simp only [Equiv.trans_apply, p.natural, q.natural]

end Path

abbrev Loop (x : Point R) := Path x x

instance (x : Point R) : Group (Loop x) where
  one := Path.refl x
  mul g h := h.trans g
  inv g := g.symm
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul_cancel g := Path.ext fun A b => (g.app A).symm_apply_apply b

namespace Loop

variable {x y : Point R}

@[simp] theorem one_app (A : Cover R) (b : Fiber x A) : (1 : Loop x).app A b = b := rfl

@[simp] theorem mul_app (g h : Loop x) (A : Cover R) (b : Fiber x A) :
    (g*h).app A b = g.app A (h.app A b) := rfl

theorem inv_app (g : Loop x) (A : Cover R) : g⁻¹.app A = (g.app A).symm := rfl

def transport (p : Path x y) : Loop y ≃* Loop x where
  toFun g := (p.trans g).trans p.symm
  invFun g := (p.symm.trans g).trans p
  left_inv g := Path.ext fun A b => by
    simp only [Path.trans, Path.symm, Equiv.trans_apply,Equiv.apply_symm_apply]
  right_inv g := Path.ext fun A b => by
    simp only [Path.trans, Path.symm, Equiv.trans_apply,Equiv.symm_apply_apply]
  map_mul' g h := Path.ext fun A b => by
    simp only [Path.trans, Path.symm, Equiv.trans_apply,mul_app,Equiv.apply_symm_apply]

theorem transport_independent {B : Type*} [CommGroup B] (χ : Loop x →* B)
    (p q : Path x y) (g : Loop y) : χ (transport p g) = χ (transport q g) := by
  let h : Loop x := p.trans q.symm
  have eq : transport q g = h * transport p g * h⁻¹ := by
    apply Path.ext
    intro A b
    simp only [mul_app,inv_app,h,transport,MulEquiv.coe_mk,Equiv.coe_fn_mk,Path.trans,
      Path.symm,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_trans_apply,
      Equiv.symm_symm]
  rw [eq,map_mul,map_mul,map_inv]
  exact (mul_inv_cancel_comm _ _).symm

def action (A : Cover R) : Loop x →* Equiv.Perm (Fiber x A) where
  toFun g := g.app A
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Topology of pointwise convergence on the finite fibers. -/
instance topology (x : Point R) : TopologicalSpace (Loop x) :=
  ⨅ A : Cover R, TopologicalSpace.induced (fun g : Loop x => g.app A) ⊥

end Loop

variable {L : Type} [Field L]

def geometricPoint (y : R →+* L) : Point R where
  Ω := AlgebraicClosure L
  map := (algebraMap L (AlgebraicClosure L)).comp y

def galoisLoop (y : R →+* L) :
    (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* Loop (geometricPoint y) where
  toFun g :=
    let e : (geometricPoint y).Ω ≃ₐ[R] (geometricPoint y).Ω :=
      { g.toRingEquiv with commutes' := fun r => g.commutes (y r) }
    { app := fun _ => { toFun := fun a => e.toAlgHom.comp a
                        invFun := fun a => e.symm.toAlgHom.comp a
                        left_inv := fun _ => AlgHom.ext fun _ => e.symm_apply_apply _
                        right_inv := fun _ => AlgHom.ext fun _ => e.apply_symm_apply _ }
      natural := fun _ _ => rfl }
  map_one' := Path.ext fun _ _ => rfl
  map_mul' _ _ := Path.ext fun _ _ => rfl

variable [Finite L]

def frobenius (y : R →+* L) : Loop (geometricPoint y) :=
  letI := Fintype.ofFinite L
  galoisLoop y (FiniteField.frobeniusAlgEquivOfAlgebraic L (AlgebraicClosure L))⁻¹

theorem frobenius_apply (y : R →+* L) (A : Cover R) (b : Fiber (geometricPoint y) A)
    (s : A.S) :
    ((frobenius y).app A b s : AlgebraicClosure L) ^ Nat.card L = b s := by
  letI := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic L (AlgebraicClosure L)).apply_symm_apply (b s)

end
end GL3LLC.AffineEtale
