import GL3LLC.LocalWeilInduction

/-!
# Determinant of induction with an odd Galois overfield

Embedding the chosen normal closure into a Galois overfield identifies
the actual Weil coset action with the action on embeddings into that
overfield. In odd degree the permutation sign is trivial.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory CubicNormalOverfield CubicEmbeddingRepresentation
  CubicInductionConstant LocalWeil FiniteGaloisRepresentations
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F T L : Type) [Field F] [Field T] [Field L]
  [Algebra F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  [Algebra F L] [Module.Finite F L] [IsGalois F L]

omit [Module.Finite F T] [Algebra.IsSeparable F T] [Module.Finite F L] in
private theorem splits_minpoly (i : T →ₐ[F] L) (x : T) :
    ((minpoly F x).map (algebraMap F L)).Splits := by
  rw [← minpoly.algHom_eq i i.injective]
  exact (inferInstance : Normal F L).splits (i x)

omit [IsGalois F L] in
private theorem extend_closure {C : Type} [Field C] [Algebra F C]
    (e : C →ₐ[F] L) (f : C →ₐ[F] AlgebraicClosure F) :
    ∃ j : L →ₐ[F] AlgebraicClosure F, ∀ x, j (e x) = f x := by
  letI : Algebra C L := e.toAlgebra
  letI : IsScalarTower F C L :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  letI : Algebra C (AlgebraicClosure F) := f.toAlgebra
  letI : IsScalarTower F C (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  letI : Module.Finite C L := Module.Finite.of_restrictScalars_finite F C L
  let h : L →ₐ[C] AlgebraicClosure F := IsAlgClosed.lift
  exact ⟨h.restrictScalars F, h.commutes⟩

omit [Module.Finite F L] in
/-- The chosen normal closure has odd degree whenever some finite Galois
overfield containing a copy of the extension has odd degree. -/
theorem CubicNormalOverfield.odd_finrank (hodd : Odd (Module.finrank F L))
    (i : T →ₐ[F] L) : Odd (Module.finrank F (overfield F T)) := by
  let e : overfield F T →ₐ[F] L := IsNormalClosure.lift (splits_minpoly F T L i)
  letI : Algebra (overfield F T) L := e.toAlgebra
  letI : IsScalarTower F (overfield F T) L :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  rw [← Module.finrank_mul_finrank F (overfield F T) L, Nat.odd_mul] at hodd
  exact hodd.1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [Module.Finite F L] in
/-- The determinant of induction of the trivial line is trivial already
for a separable extension inside a Galois extension of odd degree. -/
theorem CubicInductionConstant.discriminantDet_eq_one_of_odd_overfield
    (hodd : Odd (Module.finrank F L)) (i : T →ₐ[F] L) : discriminantDet F T = 1 := by
  have hs : permutationSign (overfield F T ≃ₐ[F] overfield F T) (T →ₐ[F] overfield F T) = 1 := by
    apply MonoidHom.ext
    intro g
    have hp : g ^ Module.finrank F (overfield F T) = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    have h := congrArg (permutationSign _ (T →ₐ[F] overfield F T)) hp
    obtain ⟨d, hd⟩ := odd_finrank F T L hodd i
    rw [map_pow, hd, pow_succ, pow_mul, permutationSign_sq, one_pow, one_mul, map_one] at h
    exact h
  unfold discriminantDet
  rw [determinantCharacter_ind_one F T (overfield F T), hs, map_one]

/-- The cosets indexing the induced Weil representation identify equivariantly
with the embeddings into any finite Galois overfield. -/
theorem LocalWeil.points_equiv_overfield (i : T →ₐ[F] L) :
    ∃ (j : L →ₐ[F] AlgebraicClosure F) (p : Points F T ≃ (T →ₐ[F] L)),
      ∀ (g : W F) (y : Points F T), p (g • y) = projection F L j g • p y := by
  let e : overfield F T →ₐ[F] L := IsNormalClosure.lift (splits_minpoly F T L i)
  obtain ⟨j, hj⟩ := extend_closure F L e (closureMap F T)
  have hb : Function.Bijective (fun y : Points F T => e.comp y) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro y z hy
      exact AlgHom.ext fun t => e.injective (DFunLike.congr_fun hy t)
    · exact (card_embeddings_eq_finrank F T (overfield F T)).trans
        (AlgHom.card_of_splits F T L (splits_minpoly F T L i)).symm
  refine ⟨j, Equiv.ofBijective _ hb, fun g y => AlgHom.ext fun t => j.injective ?_⟩
  change j (e ((g • y) t)) = j (projection F L j g (e (y t)))
  rw [hj, projection_apply, hj]
  exact projection_apply F (overfield F T) (closureMap F T) g (y t)

variable [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T]

/-- Induction of the trivial character is the pullback along a Weil
projection of the finite Galois permutation representation. -/
theorem LocalWeil.induced_one_iso_overfield (i : T →ₐ[F] L) :
    ∃ j : L →ₐ[F] AlgebraicClosure F,
      Nonempty (induced F T 1 ≅ resRep (projection F L j) (embeddingRepresentation F T L)) := by
  obtain ⟨j, p, hp⟩ := points_equiv_overfield F T L i
  let D := frame F T
  let b := D.basis (lift T 1)
  let V := resRep (projection F L j) (embeddingRepresentation F T L)
  let b' : Module.Basis (T →ₐ[F] L) ℂ V := MonoidAlgebra.basis (T →ₐ[F] L) ℂ
  let e := b.equiv b' p
  have hb (y : Points F T) : e (b y) = b' (p y) := b.equiv_apply y b' p
  refine ⟨j, ⟨Action.mkIso e.toFGModuleCatIso fun g => ?_⟩⟩
  ext : 1
  change e.toLinearMap.comp ((induced F T 1).ρ g) = (V.ρ g).comp e.toLinearMap
  apply b.ext
  intro y
  have hperm : V.ρ g (b' (p y)) = b' (projection F L j g • p y) := by
    change (embeddingRepresentation F T L).ρ (projection F L j g)
      (MonoidAlgebra.basis (T →ₐ[F] L) ℂ (p y)) =
        MonoidAlgebra.basis (T →ₐ[F] L) ℂ (projection F L j g • p y)
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply]
    exact embeddingRepresentation_single F T L _ _ _
  have hshift : (induced F T 1).ρ g (b y) = b (g • y) := by
    change (D.rep (lift T 1)).ρ g (D.basis (lift T 1) y) = D.basis (lift T 1) _
    rw [D.rep_basis, lift_one, MonoidHom.one_apply, Units.val_one, one_smul]
  change e ((induced F T 1).ρ g (b y)) = V.ρ g (e (b y))
  rw [hshift, hb, hb, hperm, hp]

end

end GL3LLC
