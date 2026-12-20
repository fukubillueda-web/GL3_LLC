import GL3LLC.WeilRestrictionTwist

/-!
# Vector induction and the projection formula for Weil groups

Use a copy of the inducing vector space at every embedding. Moving a point
by a Weil element acts on its fiber by the stabilizer cocycle. For the
restriction of an ambient representation, translating each fiber by its
chosen representative identifies the induced action with the tensor of
the permutation representation and the ambient representation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory CubicEmbeddingRepresentation CubicNormalOverfield
open scoped Classical CubicNormalOverfield

noncomputable section

/-- An action on vector-valued functions specified by an operator on each
fiber and the action on the finite set of points. -/
private def cosetAction {G X M : Type} [Group G] [Fintype X] [MulAction G X]
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (A : G → X → Module.End ℂ M) (h1 : ∀ x, A 1 x = 1)
    (hmul : ∀ g k x, A (g * k) x = A g (k • x) * A k x) : FDRep ℂ G :=
  FDRep.of (V := X → M)
    { toFun := fun g =>
        { toFun := fun v x => A g (g⁻¹ • x) (v (g⁻¹ • x))
          map_add' := by intro v w; funext x; exact map_add _ _ _
          map_smul' := by intro c v; funext x; exact map_smul _ _ _ }
      map_one' := by
        apply LinearMap.ext
        intro v
        funext x
        change A 1 ((1 : G)⁻¹ • x) (v ((1 : G)⁻¹ • x)) = v x
        rw [h1, inv_one, one_smul, Module.End.one_apply]
      map_mul' := by
        intro g k
        apply LinearMap.ext
        intro v
        funext x
        change A (g * k) ((g * k)⁻¹ • x) (v ((g * k)⁻¹ • x)) =
          A g (g⁻¹ • x) (A k (k⁻¹ • g⁻¹ • x) (v (k⁻¹ • g⁻¹ • x)))
        rw [mul_inv_rev, mul_smul, hmul, smul_inv_smul, Module.End.mul_apply] }

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra F T] [Module.Finite F T] [Algebra.IsSeparable F T]

/-- The tensor with the permutation action, written in point coordinates. -/
def permutationTensor (V : FDRep ℂ (W F)) : FDRep ℂ (W F) :=
  cosetAction (fun g (_ : Points F T) => V.ρ g)
    (fun _ => map_one V.ρ) (fun g k _ => map_mul V.ρ g k)

@[simp] theorem permutationTensor_apply (V : FDRep ℂ (W F)) (g : W F)
    (v : Points F T → V) (x : Points F T) :
    (permutationTensor F T V).ρ g v x = V.ρ g (v (g⁻¹ • x)) := rfl

theorem finrank_permutationTensor (V : FDRep ℂ (W F)) :
    Module.finrank ℂ (permutationTensor F T V) = Module.finrank F T * Module.finrank ℂ V := by
  change Module.finrank ℂ (Points F T → V) = _
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_embeddings_eq_finrank F T (overfield F T)]

theorem smooth_permutationTensor (V : FDRep ℂ (W F)) (hV : smooth F V) :
    smooth F (permutationTensor F T V) := by
  obtain ⟨A, hA⟩ := hV
  obtain ⟨B, hB⟩ := projection_open_kernel F (overfield F T) (closureMap F T)
  refine ⟨A ∪ B, fun g hg => ?_⟩
  have hg' : toClosureGroup F T g = 1 := hB _ (small_mono F Finset.subset_union_right hg)
  apply LinearMap.ext
  intro v
  funext x
  have hfix : g⁻¹ • x = x := by
    change toClosureGroup F T g⁻¹ • x = _
    rw [map_inv, hg', inv_one, one_smul]
  rw [permutationTensor_apply, hfix, hA g (small_mono F Finset.subset_union_left hg)]
  rfl

variable [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T]

/-- Induction of an arbitrary finite-dimensional representation of the upper Weil group. -/
def vectorInduced (U : FDRep ℂ (W T)) : FDRep ℂ (W F) :=
  cosetAction (fun g x => U.ρ ((frame F T).cocycle g x))
    (fun x => by rw [MonomialInduction.Frame.cocycle_one, map_one])
    (fun g k x => by rw [MonomialInduction.Frame.cocycle_mul, map_mul])

@[simp] theorem vectorInduced_apply (U : FDRep ℂ (W T)) (g : W F)
    (v : Points F T → U) (x : Points F T) :
    (vectorInduced F T U).ρ g v x =
      U.ρ ((frame F T).cocycle g (g⁻¹ • x)) (v (g⁻¹ • x)) := rfl

theorem finrank_vectorInduced (U : FDRep ℂ (W T)) :
    Module.finrank ℂ (vectorInduced F T U) = Module.finrank F T * Module.finrank ℂ U := by
  change Module.finrank ℂ (Points F T → U) = _
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    card_embeddings_eq_finrank F T (overfield F T)]

theorem smooth_vectorInduced (U : FDRep ℂ (W T)) (hU : smooth T U) :
    smooth F (vectorInduced F T U) := by
  obtain ⟨S, hS⟩ := hU
  obtain ⟨A, hA⟩ := small_for_extension F T S
  let D := frame F T
  let B := Finset.univ.biUnion fun x : Points F T => A.map (D.s x).val.toEquiv.toEmbedding
  refine ⟨A ∪ B, fun g hg => ?_⟩
  have hg' := (hA g (small_mono F Finset.subset_union_left hg)).1
  apply LinearMap.ext
  intro v
  funext x
  have hfix : g • x = x := by
    change toClosureGroup F T g • x = _
    rw [hg', one_smul]
  have hsmall : small F (A.map (D.s x).val.toEquiv.toEmbedding) g := by
    refine small_mono F ?_ hg
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hz⟩)
  have hc : small T S (D.cocycle g x) := by
    apply (hA _ (small_conj F (D.s x) g A hsmall)).2
    change D.i (D.cocycle g x) = _
    rw [D.i_cocycle, hfix]
  rw [vectorInduced_apply, inv_smul_eq_iff.mpr hfix.symm, hS _ hc]
  rfl

/-- Transport along the chosen representatives identifies the induced
restriction with the permutation tensor. -/
theorem projection_formula (V : FDRep ℂ (W F)) :
    Nonempty (vectorInduced F T (restrict F T V) ≅ permutationTensor F T V) := by
  let D := frame F T
  let L : (Points F T → V) ≃ₗ[ℂ] (Points F T → V) :=
    { toFun := fun v x => V.ρ (D.s x) (v x)
      invFun := fun v x => V.ρ (D.s x)⁻¹ (v x)
      map_add' := by intro v w; funext x; exact map_add _ _ _
      map_smul' := by intro c v; funext x; exact map_smul _ _ _
      left_inv := by
        intro v
        funext x
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := by
        intro v
        funext x
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine ⟨Action.mkIso L.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change L.toLinearMap.comp ((vectorInduced F T (restrict F T V)).ρ g) =
    ((permutationTensor F T V).ρ g).comp L.toLinearMap
  apply LinearMap.ext
  intro v
  funext x
  change V.ρ (D.s x) (V.ρ (D.i (D.cocycle g (g⁻¹ • x))) (v (g⁻¹ • x))) =
    V.ρ g (V.ρ (D.s (g⁻¹ • x)) (v (g⁻¹ • x)))
  have h := D.s_mul_i_cocycle g (g⁻¹ • x)
  rw [smul_inv_smul] at h
  rw [← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply]

end
end GL3LLC.LocalWeil
