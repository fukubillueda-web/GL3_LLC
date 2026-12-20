import GL3LLC.AffineCharacter

/-!
# Compactness of affine étale loops and finite discrete characters

Naturality cuts out a closed subset of the product of the finite
permutation groups. Consequently every continuous character with
discrete values has finite image.
-/

namespace GL3LLC.AffineEtale

variable {R : Type} [CommRing R] (x : Point R)

instance Loop.compactSpace : CompactSpace (Loop x) := by
  let P (A : Cover R) := Equiv.Perm (Fiber x A)
  letI : ∀ A : Cover R, TopologicalSpace (P A) := fun _ => ⊥
  letI : ∀ A : Cover R, DiscreteTopology (P A) := fun _ => ⟨rfl⟩
  letI : ∀ A : Cover R, Finite (P A) := fun _ => inferInstanceAs (Finite (Equiv.Perm (Fiber x _)))
  let ι : Loop x → ∀ A, P A := fun g A => g.app A
  have h : Topology.IsClosedEmbedding ι := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
      rfl
    · intro g h he
      exact Path.ext fun A b => Equiv.congr_fun (congrFun he A) b
    · have hr : Set.range ι = {g : ∀ A, P A | ∀ (A B : Cover R)
          (f : A.S →ₐ[R] B.S) (b : Fiber x B), g A (b.comp f) = (g B b).comp f} := by
        ext g
        constructor
        · rintro ⟨p,rfl⟩ A B f b
          exact p.natural f b
        · intro hg
          exact ⟨⟨g, fun {A B} => hg A B⟩, rfl⟩
      rw [hr]
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun f =>
        isClosed_iInter fun b => ?_
      letI : TopologicalSpace (Fiber x A) := ⊥
      letI : DiscreteTopology (Fiber x A) := ⟨rfl⟩
      apply isClosed_eq
      · exact Continuous.comp (g := fun σ : P A => σ (b.comp f))
          continuous_of_discreteTopology (continuous_apply A)
      · exact Continuous.comp (g := fun σ : P B => (σ b).comp f)
          continuous_of_discreteTopology (continuous_apply B)
  exact h.compactSpace

/-- A continuous discrete character of the étale fundamental group
takes only finitely many values. -/
theorem Character.finite_range {x : Point R} {B : Type*} [CommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] (χ : Character x B) :
    Set.Finite (Set.range χ.val) :=
  (isCompact_range χ.property).finite_of_discrete

end GL3LLC.AffineEtale
