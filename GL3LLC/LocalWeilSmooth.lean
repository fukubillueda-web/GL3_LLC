import GL3LLC.LocalWeilInduction

/-!
# Open kernels for induced Weil representations

The stabilizer of a finite set in inertia gives the neighborhoods we need.
A small subgroup over the base is carried into a prescribed small subgroup
over the extension. Intersecting the corresponding conjugate neighborhoods
handles all the coordinates in the induced space at once.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicNormalOverfield CategoryTheory
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem smooth_twist (V : FDRep ℂ (W F)) (χ : ContinuousQuasiChar F)
    (hV : smooth F V) : smooth F (twist V (lift F χ)) := by
  obtain ⟨A, hA⟩ := hV
  obtain ⟨B, hB⟩ := smooth_lift F χ
  refine ⟨A ∪ B, fun g hg => ?_⟩
  have ha := hA g (small_mono F Finset.subset_union_left hg)
  have hb := hB g (small_mono F Finset.subset_union_right hg)
  change (lift F χ g : ℂ) • V.ρ g = (1 : Module.End ℂ V)
  rw [ha, hb, Units.val_one, one_smul]

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- A neighborhood on the base prescribing both a trivial finite
permutation and smallness inside the stabilizer. -/
theorem small_for_extension (T : Finset (AlgebraicClosure E)) :
    ∃ A, ∀ g, small F A g → toClosureGroup F E g = 1 ∧
      ∀ h : W E, inclusion F E h = g → small E T h := by
  obtain ⟨S, hS⟩ := projection_open_kernel F (overfield F E) (closureMap F E)
  let σ := closureEquiv F E
  refine ⟨S ∪ T.map σ.toEquiv.toEmbedding, fun g hg =>
    ⟨hS _ (small_mono F Finset.subset_union_left hg), ?_⟩⟩
  rintro h rfl
  have hfix (z : AlgebraicClosure E) (hz : (inclusion F E h).val (σ z) = σ z) :
      h.val z = z := by
    apply σ.injective
    exact (inclusion_apply F E h z).symm.trans hz
  constructor
  · rintro z ⟨n, hn, hz⟩
    apply hfix
    apply hg.1
    have hchar : residueCharacteristic F = residueCharacteristic E := by
      letI : Algebra (ResidueField F) (ResidueField E) := (extensionResidueMap F E).toAlgebra
      exact Algebra.ringChar_eq _ _
    exact ⟨n, hchar.symm ▸ hn, by rw [← map_pow, hz, map_one]⟩
  · intro z hz
    exact hfix z (hg.2 _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨z, hz, rfl⟩)))

/-- No continuity assumption on the extension character is needed. -/
theorem smooth_of_restriction (φ : W F →* ℂˣ)
    (hφ : smoothChar E (φ.comp (inclusion F E))) : smoothChar F φ := by
  obtain ⟨T, hT⟩ := hφ
  obtain ⟨A, hA⟩ := small_for_extension F E T
  refine ⟨A, ?_⟩
  intro g hg
  obtain ⟨htriv, hsmall⟩ := hA g hg
  have hfix : g • base F E = base F E := by
    change toClosureGroup F E g • base F E = _
    rw [htriv, one_smul]
  obtain ⟨h, rfl⟩ := (stabilizer_base F E g).mp hfix
  exact hT h (hsmall h rfl)

theorem smooth_induced (χ : ContinuousQuasiChar E) : smooth F (induced F E χ) := by
  obtain ⟨T, hT⟩ := smooth_lift E χ
  obtain ⟨A, hA⟩ := small_for_extension F E T
  let D := frame F E
  let B := Finset.univ.biUnion fun y : Points F E => A.map (D.s y).val.toEquiv.toEmbedding
  refine ⟨A ∪ B, ?_⟩
  intro g hg
  have htriv := (hA g (small_mono F Finset.subset_union_left hg)).1
  change (D.rep (lift E χ)).ρ g = 1
  apply (D.basis (lift E χ)).ext
  intro y
  have hfix : g • y = y := by
    change toClosureGroup F E g • y = _
    rw [htriv, one_smul]
  have hg' : small F (A.map (D.s y).val.toEquiv.toEmbedding) g := by
    refine small_mono F ?_ hg
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, hz⟩)
  have hc : small E T (D.cocycle g y) := by
    apply (hA _ (small_conj F (D.s y) g A hg')).2
    change D.i (D.cocycle g y) = _
    rw [D.i_cocycle, hfix]
  rw [D.rep_basis, hT _ hc, hfix, Units.val_one, one_smul, Module.End.one_apply]

/-- Any extension of the inducing line is smooth and therefore forces
a norm pullback by the restriction square of class field theory. -/
theorem norm_of_extension [IsTopologicalRing F] [IsModuleTopology F E]
    (χ : ContinuousQuasiChar E) (φ : W F →* ℂˣ)
    (hφ : φ.comp (inclusion F E) = lift E χ) :
    ∃ ν : ContinuousQuasiChar F, ν.compNorm = χ := by
  have hs := smooth_of_restriction F E φ (hφ.symm ▸ smooth_lift E χ)
  obtain ⟨ν, rfl⟩ := ((reciprocity F).2 φ).mp hs
  refine ⟨ν, lift_injective E ?_⟩
  rw [lift_compNorm, hφ]

end
end GL3LLC.LocalWeil
