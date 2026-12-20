import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Induced
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Complex.Basic

/-!
# Concrete finite-dimensional representations for finite Galois groups

These constructions use Mathlib's actual linear representations. They can
be applied to `Gal(L/F)` and its subgroup homomorphisms directly. Induction
is Mathlib's tensor-coinvariant construction; permutation signs are the
signs of the actual action permutations. No local-constant function or
classical axiom is introduced here.

The groups and action sets are kept in `Type` so all carriers lie in the
universe used by `FDRep ℂ`.
-/

namespace GL3LLC.FiniteGaloisRepresentations

noncomputable section

open scoped Classical

variable {G H J : Type} [Group G] [Group H] [Group J]

/-- A multiplicative complex character acts on the complex line by
scalar multiplication. -/
def lineRep (chi : G →* ℂˣ) : FDRep ℂ G :=
  FDRep.of
    { toFun := fun g => (chi g : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      map_one' := by ext; simp
      map_mul' := by intro g h; ext; simp [mul_comm] }

@[simp]
theorem lineRep_apply (chi : G →* ℂˣ) (g : G) (z : ℂ) :
    (lineRep chi).ρ g z = (chi g : ℂ) * z := rfl

/-- The character representation has actual dimension one. -/
@[simp]
theorem lineRep_finrank (chi : G →* ℂˣ) :
    Module.finrank ℂ (lineRep chi) = 1 := by
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

/-- Linearization of a finite group action, on its monoid-algebra basis. -/
def permRep (G X : Type) [Group G] [Fintype X] [MulAction G X] : FDRep ℂ G := by
  letI : Module.Finite ℂ (MonoidAlgebra ℂ X) :=
    Module.Finite.of_basis (MonoidAlgebra.basis X ℂ)
  exact FDRep.of (Representation.ofMulAction ℂ G X)

@[simp]
theorem permRep_single (G X : Type) [Group G] [Fintype X] [MulAction G X]
    (g : G) (x : X) (c : ℂ) :
    (permRep G X).ρ g (MonoidAlgebra.single x c) =
      MonoidAlgebra.single (g • x) c :=
  Representation.ofMulAction_single g x c

/-- The permutation representation has one basis vector for each point. -/
@[simp]
theorem permRep_finrank (G X : Type) [Group G] [Fintype X] [MulAction G X] :
    Module.finrank ℂ (permRep G X) = Fintype.card X := by
  change Module.finrank ℂ (MonoidAlgebra ℂ X) = Fintype.card X
  exact Module.finrank_eq_card_basis (MonoidAlgebra.basis X ℂ)

/-- The finite direct sum, realized on the product of the carriers. -/
def sumRep (V W : FDRep ℂ G) : FDRep ℂ G :=
  FDRep.of (Representation.prod V.ρ W.ρ)

@[simp]
theorem sumRep_apply (V W : FDRep ℂ G) (g : G) (v : V) (w : W) :
    (sumRep V W).ρ g (v, w) = (V.ρ g v, W.ρ g w) := rfl

@[simp]
theorem sumRep_finrank (V W : FDRep ℂ G) :
    Module.finrank ℂ (sumRep V W) = Module.finrank ℂ V + Module.finrank ℂ W := by
  change Module.finrank ℂ (V × W) = _
  exact Module.finrank_prod

/-- Actual induction along a homomorphism into a finite group. Finiteness
comes from the finite tensor product before passing to coinvariants. -/
def indRep [Fintype G] (i : H →* G) (V : FDRep ℂ H) : FDRep ℂ G := by
  letI : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  exact FDRep.of (Representation.ind i V.ρ)

@[simp]
theorem indRep_apply [Fintype G] (i : H →* G) (V : FDRep ℂ H)
    (g : G) (x : Representation.IndV i V.ρ) :
    (indRep i V).ρ g x = Representation.ind i V.ρ g x := rfl

/-- Restriction, including inflation along a finite Galois quotient. -/
def resRep (i : H →* G) (V : FDRep ℂ G) : FDRep ℂ H :=
  FDRep.of (V.ρ.comp i)

@[simp]
theorem resRep_apply (i : H →* G) (V : FDRep ℂ G) (h : H) (v : V) :
    (resRep i V).ρ h v = V.ρ (i h) v := rfl

@[simp]
theorem resRep_lineRep (i : H →* G) (chi : G →* ℂˣ) :
    resRep i (lineRep chi) = lineRep (chi.comp i) := rfl

@[simp]
theorem resRep_sumRep (i : H →* G) (V W : FDRep ℂ G) :
    resRep i (sumRep V W) = sumRep (resRep i V) (resRep i W) := rfl

@[simp]
theorem resRep_comp (i : H →* G) (j : J →* H) (V : FDRep ℂ G) :
    resRep j (resRep i V) = resRep (i.comp j) V := rfl

/-- The sign of the actual permutation action, regarded as a complex
unit-valued group character. -/
def permutationSign (G X : Type) [Group G] [Fintype X] [MulAction G X] : G →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    ((Equiv.Perm.sign : Equiv.Perm X →* ℤˣ).comp (MulAction.toPermHom G X))

@[simp]
theorem permutationSign_apply (G X : Type) [Group G] [Fintype X] [MulAction G X]
    (g : G) :
    (permutationSign G X g : ℂ) =
      ((Equiv.Perm.sign (MulAction.toPermHom G X g) : ℤ) : ℂ) := rfl

/-- The sign character has order dividing two, pointwise. -/
@[simp]
theorem permutationSign_sq (G X : Type) [Group G] [Fintype X] [MulAction G X]
    (g : G) : permutationSign G X g ^ 2 = 1 := by
  change (Units.map (Int.castRingHom ℂ).toMonoidHom
    (Equiv.Perm.sign (MulAction.toPermHom G X g))) ^ 2 = 1
  rw [← map_pow, Int.units_sq, map_one]

end

end GL3LLC.FiniteGaloisRepresentations
