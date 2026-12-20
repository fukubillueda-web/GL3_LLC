import GL3LLC.FourierNumerical

/-!
# Degree-one induction in the Fourier bridge

When the extension has degree one, evaluation at the unique coset
identifies the induced representation with the pullback line.
The numerical functional is invariant under this identification,
including its determinant on inertia invariants.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open CategoryTheory LocalWeil FiniteGaloisRepresentations
open scoped Classical GL3LLC.LocalWeil GL3LLC.CubicNormalOverfield

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Invariance

variable (V V' : FDRep ℂ (W F))

/-- An isomorphism intertwines the actions on inertia invariants. -/
theorem inertia_iso (i : V ≅ V') :
    ∃ e : inertiaFixed F V ≃ₗ[ℂ] inertiaFixed F V',
      ∀ g v, e (inertiaFixedAction F V g v) = inertiaFixedAction F V' g (e v) := by
  let T := FDRep.isoToLinearEquiv i
  have ht (g : W F) (v : V) : T (V.ρ g v) = V'.ρ g (T v) := by
    rw [FDRep.Iso.conj_ρ i]
    change T _ = T (V.ρ g (T.symm (T v)))
    rw [T.symm_apply_apply]
  have hi : (inertiaFixed F V).map T.toLinearMap = inertiaFixed F V' := by
    apply Submodule.ext
    intro y
    obtain ⟨v, rfl⟩ := T.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    simp only [mem_inertiaFixed, ← ht, T.injective.eq_iff]
  exact ⟨T.ofSubmodules _ _ hi, fun g v => Subtype.ext (ht g v.val)⟩

theorem inertia_det_iso (i : V ≅ V') (g : W F) :
    LinearMap.det (-inertiaFixedAction F V g) =
      LinearMap.det (-inertiaFixedAction F V' g) := by
  obtain ⟨e, he⟩ := inertia_iso F V V' i
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro v
  change e (-(inertiaFixedAction F V g (e.symm v))) = -(inertiaFixedAction F V' g v)
  rw [map_neg, he, e.apply_symm_apply]

theorem numerical_iso (hs : smooth F V) (hs' : smooth F V') (i : V ≅ V')
    (ψ : LocalAddCharData F) (g : W F) :
    numerical F V ψ g = numerical F V' ψ g := by
  rw [numerical, numerical, artinConductor_iso F ψ V V' hs hs' i,
    inertia_det_iso F V V' i, ← epsilon_half, ← epsilon_half, epsilon_iso F V V' hs hs' i]

theorem swan_eq_of_iso (hs : smooth F V) (hs' : smooth F V') (i : V ≅ V') :
    swan F V = swan F V' := by
  obtain ⟨e, _⟩ := inertia_iso F V V' i
  obtain ⟨ψ, _⟩ := CubicResidueData.exists_conductor_neg_one F
  rw [swan, swan, artinConductor_iso F ψ V V' hs hs' i,
    (FDRep.isoToLinearEquiv i).finrank_eq, e.finrank_eq]

end Invariance

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]

/-- Pull back a line character by the scalar inclusion. -/
def pullLine (χ : ContinuousQuasiChar E) : ContinuousQuasiChar F :=
  ⟨χ.toMonoidHom.comp (Units.map (algebraMap F E).toMonoidHom),
    χ.continuous.comp (Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F E))⟩

@[simp] theorem pullLine_apply (χ : ContinuousQuasiChar E) (x : Fˣ) :
    pullLine F E χ x = χ (Units.map (algebraMap F E).toMonoidHom x) := rfl

@[simp] theorem pullLine_one : pullLine F E 1 = 1 := rfl

variable [Module.Finite F E] [Algebra.IsSeparable F E] (hd : Module.finrank F E = 1)
  (χ : ContinuousQuasiChar E)

include hd

/-- In degree one, transfer is given by the unique cocycle value.
Evaluation at this coset gives the desired intertwiner. -/
theorem degree_one_induction :
    Nonempty (induced F E χ ≅ lineRep (lift F (pullLine F E χ))) := by
  let D := frame F E
  let θ := lift E χ
  have hc : Fintype.card (Points F E) = 1 :=
    (D.finrank_rep θ).symm.trans ((induced_finrank F E χ).trans hd)
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc
  letI : Unique (Points F E) := u
  let T : D.rep θ ≃ₗ[ℂ] ℂ :=
    (D.basis θ).equivFun.trans (LinearEquiv.funUnique (Points F E) ℂ ℂ)
  refine ⟨Action.mkIso T.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change T.toLinearMap.comp ((D.rep θ).ρ g) =
    ((lineRep (lift F (pullLine F E χ))).ρ g).comp T.toLinearMap
  apply LinearMap.ext
  intro v
  have ht := recMap_transfer F E D rfl g
  rw [Fintype.prod_unique] at ht
  have he := D.coord_rep_smul θ g default v
  rw [Subsingleton.elim (g • (default : Points F E)) default, show θ = lift E χ from rfl,
    lift_apply, ht] at he
  exact he

theorem degree_one_numerical (ψ : LocalAddCharData F) (g : W F) :
    numerical F (induced F E χ) ψ g =
      numerical F (lineRep (lift F (pullLine F E χ))) ψ g := by
  obtain ⟨i⟩ := degree_one_induction F E hd χ
  exact numerical_iso F _ _ (smooth_induced F E χ)
    (smooth_line F (canonicalLocalQuasiCharData F (pullLine F E χ))) i ψ g

theorem degree_one_swan :
    swan F (induced F E χ) = swan F (lineRep (lift F (pullLine F E χ))) := by
  obtain ⟨i⟩ := degree_one_induction F E hd χ
  exact swan_eq_of_iso F _ _ (smooth_induced F E χ)
    (smooth_line F (canonicalLocalQuasiCharData F (pullLine F E χ))) i

end

end GL3LLC.Fourier
