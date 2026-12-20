import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Isomorphism classes of finite-dimensional irreducible representations

Representatives retain their complex vector spaces and actions. Dimension
and the trace character are independent of the chosen representative.
-/

namespace GL3LLC.FiniteIrreducible

/-- A finite-dimensional irreducible complex representation. -/
structure Irrep (G : Type) [Group G] where
  space : Type
  [add : AddCommGroup space]
  [modul : Module ℂ space]
  [fd : FiniteDimensional ℂ space]
  rep : Representation ℂ G space
  irr : rep.IsIrreducible

attribute [instance] Irrep.add Irrep.modul Irrep.fd Irrep.irr

variable {G : Type} [Group G]

instance Irrep.setoid : Setoid (Irrep G) where
  r A B := Nonempty (Representation.Equiv A.rep B.rep)
  iseqv := {
    refl := fun A => ⟨Representation.Equiv.refl A.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩ }

/-- The set of isomorphism classes. -/
abbrev Class (G : Type) [Group G] := Quotient (Irrep.setoid (G := G))

def Irrep.cls (A : Irrep G) : Class G := Quotient.mk _ A

theorem Irrep.cls_eq_iff (A B : Irrep G) :
    A.cls = B.cls ↔ Nonempty (Representation.Equiv A.rep B.rep) :=
  Quotient.eq

theorem Irrep.cls_surjective : Function.Surjective (Irrep.cls (G := G)) :=
  Quotient.mk_surjective

noncomputable def Class.dim : Class G → ℕ :=
  Quotient.lift (fun A : Irrep G => Module.finrank ℂ A.space)
    (fun _ _ ⟨i⟩ => i.toLinearEquiv.finrank_eq)

noncomputable def Class.character : Class G → G → ℂ :=
  Quotient.lift (fun A : Irrep G => A.rep.character)
    (fun _ _ ⟨i⟩ => Representation.char_iso i)

@[simp] theorem Irrep.dim_cls (A : Irrep G) : A.cls.dim = Module.finrank ℂ A.space := rfl

@[simp] theorem Irrep.character_cls (A : Irrep G) (g : G) :
    A.cls.character g = LinearMap.trace ℂ A.space (A.rep g) := rfl

@[simp] theorem Class.character_one (c : Class G) : c.character 1 = c.dim := by
  obtain ⟨A,rfl⟩ := Irrep.cls_surjective c
  exact A.rep.char_one

theorem Class.dim_pos (c : Class G) : 0 < c.dim := by
  obtain ⟨A,rfl⟩ := Irrep.cls_surjective c
  rw [Irrep.dim_cls, Module.finrank_pos_iff_exists_ne_zero]
  by_contra! h
  apply (IsSimpleOrder.bot_ne_top (α := Subrepresentation A.rep))
  apply Subrepresentation.toSubmodule_injective
  change (⊥ : Submodule ℂ A.space) = ⊤
  exact le_antisymm bot_le fun v _ => h v

/-- Pairing with the inverse character extracts the multiplicity. -/
noncomputable def Class.coeff [Fintype G] (c : Class G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g, f g * c.character g⁻¹
  map_add' f h := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' z f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
    ring

open scoped Classical in
theorem Class.coeff_character [Fintype G] (c d : Class G) :
    c.coeff d.character = if c = d then 1 else 0 := by
  obtain ⟨A,rfl⟩ := Irrep.cls_surjective c
  obtain ⟨B,rfl⟩ := Irrep.cls_surjective d
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  change (Nat.card G : ℂ)⁻¹ * (∑ g, B.rep.character g * A.rep.character g⁻¹) = _
  simp only [Representation.char_orthonormal, Irrep.cls_eq_iff]

theorem Class.independent [Finite G] :
    LinearIndependent ℂ (Class.character (G := G)) := by
  classical
  letI := Fintype.ofFinite G
  rw [linearIndependent_iff']
  intro s f h c hc
  have he := congrArg c.coeff h
  rw [map_sum, map_zero] at he
  simpa [map_smul, Class.coeff_character,hc] using he

instance Class.finite [Finite G] : Finite (Class G) :=
  (Class.independent (G := G)).finite

end GL3LLC.FiniteIrreducible
