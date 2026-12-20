import GL3LLC.FiniteIrreducible
import Mathlib.RepresentationTheory.Maschke

/-!
# The regular character as a sum over irreducible classes

Maschke's theorem and orthogonality give the expansion of any finite
character in irreducible characters. On the left regular representation,
the basis indexed by the group makes the trace and every multiplicity explicit.
-/

namespace GL3LLC.FiniteIrreducible

variable {G : Type} [Group G]

/-- Complementary invariant spaces give a sum of trace characters. -/
theorem character_add {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (A B : Subrepresentation ρ) (h : IsCompl A B) :
    ρ.character = A.toRepresentation.character + B.toRepresentation.character := by
  have h' : IsCompl A.toSubmodule B.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨congrArg Subrepresentation.toSubmodule h.inf_eq_bot,
      congrArg Subrepresentation.toSubmodule h.sup_eq_top⟩
  let e := Submodule.prodEquivOfIsCompl _ _ h'
  funext g
  let T := (A.toRepresentation g).prodMap (B.toRepresentation g)
  have hT : e.conj T = ρ g := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change e (T (e.symm (e w))) = ρ g (e w)
    rw [e.symm_apply_apply]
    change ρ g w.1.val + ρ g w.2.val = ρ g (w.1.val + w.2.val)
    rw [map_add]
  change LinearMap.trace ℂ V (ρ g) = _ + _
  rw [← hT, LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

section Expansion

variable [Fintype G] [Fintype (Class G)]

/-- Orthogonality reconstructs a character, by induction on the dimension. -/
private theorem expansion_by_dim (n : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → ∀ g : G,
      ∑ c : Class G, c.coeff ρ.character * c.character g = ρ.character g := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim g
    rcases subsingleton_or_nontrivial V with hzero | hpos
    · have hχ : ρ.character = 0 := by
        funext x
        rw [Representation.character, Subsingleton.elim (ρ x) 0, map_zero]
        rfl
      simp [hχ]
    by_cases hirr : ρ.IsIrreducible
    · let A : Irrep G := {space := V, rep := ρ, irr := hirr}
      change ∑ c : Class G, c.coeff A.cls.character * c.character g = A.cls.character g
      simp only [Class.coeff_character, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hproper : ∃ A : Subrepresentation ρ, A ≠ ⊥ ∧ A ≠ ⊤ := by
      by_contra! h
      apply hirr
      refine (isSimpleOrder_iff _).mpr ⟨?_,fun A => or_iff_not_imp_left.mpr (h A)⟩
      exact ⟨⊥,⊤,fun h => (bot_ne_top (α := Submodule ℂ V))
        (congrArg Subrepresentation.toSubmodule h)⟩
    obtain ⟨A,hA,hA'⟩ := hproper
    obtain ⟨B,hAB⟩ := exists_isCompl A
    have hB : B ≠ ⊤ := by
      intro h
      exact hA (by simpa only [h,inf_top_eq] using hAB.inf_eq_bot)
    have small (S : Subrepresentation ρ) (hS : S ≠ ⊤) : Module.finrank ℂ S.toSubmodule < n := by
      rw [← hdim]
      exact Submodule.finrank_lt (fun he => hS (Subrepresentation.toSubmodule_injective he))
    have ha := ih _ (small A hA') A.toRepresentation rfl g
    have hb := ih _ (small B hB) B.toRepresentation rfl g
    rw [character_add A B hAB]
    simp only [map_add,add_mul,Finset.sum_add_distrib,ha,hb,Pi.add_apply]

theorem character_expansion {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    ∑ c : Class G, c.coeff ρ.character * c.character g = ρ.character g :=
  expansion_by_dim _ ρ rfl g

end Expansion

/-- In the group algebra basis, left translation fixes all basis elements
at the identity and none at every other group element. -/
theorem regular_character [Finite G] [DecidableEq G] (g : G) :
    (Representation.leftRegular ℂ G).character g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  letI := Fintype.ofFinite G
  let b := MonoidAlgebra.basis G ℂ
  have he (x : G) : (Representation.leftRegular ℂ G) g (b x) = b (g*x) :=
    Representation.ofMulAction_single g x 1
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, he, Module.Basis.repr_self,
    Finsupp.single_apply, mul_eq_right]
  split <;> simp [*, Nat.card_eq_fintype_card]

theorem Class.coeff_regular [Fintype G] (c : Class G) :
    c.coeff (Representation.leftRegular ℂ G).character = c.dim := by
  classical
  simp [Class.coeff, regular_character, ite_mul]

/-- Each irreducible character occurs in the regular character with
multiplicity equal to its dimension. -/
theorem regular_sum [Finite G] [Fintype (Class G)] [DecidableEq G] (g : G) :
    ∑ c : Class G, (c.dim : ℂ) * c.character g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  letI := Fintype.ofFinite G
  simpa only [Class.coeff_regular, regular_character] using
    character_expansion (Representation.leftRegular ℂ G) g

end GL3LLC.FiniteIrreducible
