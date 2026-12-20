import GL3LLC.DeterminantDescent
import GL3LLC.LocalWeilGalois
import GL3LLC.LocalWeilInertia

/-!
# Descent through an inclusion and the Weil group application

We pass from literal uniqueness on the original vector space to uniqueness
up to isomorphism of an arbitrary extension. For the Weil group, normality
and the required index are consequences of Galois projection. Smoothness
follows on transferring a basic open subgroup from the upper field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open CategoryTheory FiniteGaloisRepresentations CubicInductionConstant

noncomputable section

namespace DeterminantDescent

variable {G H : Type} [Group G] [Group H]
  (i : H →* G) (V : FDRep ℂ H)

/-- Invariance up to isomorphism under conjugation. With normal image
the relation on x and y picks out y uniquely for each g,x. -/
def Invariant : Prop :=
  ∀ g : G, ∃ A : (Module.End ℂ V)ˣ, ∀ x y : H,
    g * i x = i y * g → A.val * V.ρ x = V.ρ y * A.val

theorem exists_unique_along (hi : Function.Injective i) [i.range.Normal]
    [Finite (G ⧸ i.range)]
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hd : 0 < Module.finrank ℂ V) (hinv : Invariant i V)
    (ω : G →* ℂˣ) (hω : ω.comp i = determinantCharacter V)
    (hcop : i.range.index.Coprime (Module.finrank ℂ V)) :
    ∃! ρ : Representation ℂ G V, (∀ x : H, ρ (i x) = V.ρ x) ∧
      ∀ g, LinearMap.det (ρ g) = (ω g : ℂ) := by
  let e := MonoidHom.ofInjective hi
  let T := resRep e.symm.toMonoidHom V
  have hT (x : H) : T.ρ (e x) = V.ρ x := by
    change V.ρ (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hirr : ∀ U : Submodule ℂ T, (∀ g v, v ∈ U → T.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    apply hV U
    intro g v hv
    have hh := hU (e g) v hv
    rwa [hT] at hh
  have hinv' : ∀ g : G, ∃ A : (Module.End ℂ T)ˣ, ∀ x y : i.range,
      g * x.val = y.val * g → A.val * T.ρ x = T.ρ y * A.val := by
    intro g
    obtain ⟨A, hA⟩ := hinv g
    refine ⟨A, ?_⟩
    intro x y h
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hT, hT]
    exact hA x y h
  have hω' (x : i.range) : ω x.val = determinantCharacter T x := by
    obtain ⟨x, rfl⟩ := e.surjective x
    apply Units.ext
    change (ω (i x) : ℂ) = LinearMap.det (T.ρ (e x))
    rw [hT]
    exact congrArg Units.val (DFunLike.congr_fun hω x)
  obtain ⟨ρ, ⟨he, ha⟩, hu⟩ := exists_unique i.range T hirr hd hinv' ω hω' hcop
  refine ⟨ρ, ⟨fun x => (he (e x)).trans (hT x), ha⟩, ?_⟩
  rintro σ ⟨hs, hd'⟩
  refine hu σ ⟨?_, hd'⟩
  intro x
  obtain ⟨x, rfl⟩ := e.surjective x
  exact (hs x).trans (hT x).symm

theorem extension_unique_up_to_iso (ω : G →* ℂˣ)
    (ρ : Representation ℂ G V)
    (hu : ∀ σ : Representation ℂ G V, (∀ x : H, σ (i x) = V.ρ x) ∧
      (∀ g, LinearMap.det (σ g) = (ω g : ℂ)) → σ = ρ)
    (T : FDRep ℂ G) (hres : Nonempty (resRep i T ≅ V))
    (hdet : determinantCharacter T = ω) :
    Nonempty (T ≅ FDRep.of ρ) := by
  obtain ⟨j⟩ := hres
  let e : T ≃ₗ[ℂ] V := FDRep.isoToLinearEquiv j
  let σ : Representation ℂ G V := e.conjRingEquiv.toMonoidHom.comp T.ρ
  have he (g : G) : σ g = e.conj (T.ρ g) := rfl
  have hσ : σ = ρ := by
    apply hu
    constructor
    · intro x
      exact (FDRep.Iso.conj_ρ j x).symm
    · intro g
      rw [he, ← hdet]
      exact LinearMap.det_conj (T.ρ g) e
  rw [← hσ]
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change e.toLinearMap.comp (T.ρ g) = (σ g).comp e.toLinearMap
  rw [he]
  ext x
  exact (congrArg (fun z => e (T.ρ g z)) (e.symm_apply_apply x)).symm

theorem iso_of_agree (ρ : Representation ℂ G V) (he : ∀ x : H, ρ (i x) = V.ρ x) :
    Nonempty (resRep i (FDRep.of ρ) ≅ V) := by
  have he' : ρ.comp i = V.ρ := MonoidHom.ext he
  change Nonempty (FDRep.of (V := V) (ρ.comp i) ≅ FDRep.of (V := V) V.ρ)
  rw [he']
  exact ⟨Iso.refl _⟩

theorem descent (hi : Function.Injective i) [i.range.Normal] [Finite (G ⧸ i.range)]
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hd : 0 < Module.finrank ℂ V) (hinv : Invariant i V)
    (ω : G →* ℂˣ) (hω : ω.comp i = determinantCharacter V)
    (hcop : i.range.index.Coprime (Module.finrank ℂ V)) :
    ∃ B : FDRep ℂ G, Nonempty (resRep i B ≅ V) ∧ determinantCharacter B = ω ∧
      ∀ T : FDRep ℂ G, Nonempty (resRep i T ≅ V) → determinantCharacter T = ω →
        Nonempty (T ≅ B) := by
  obtain ⟨ρ, ⟨he, ha⟩, hu⟩ := exists_unique_along i V hi hV hd hinv ω hω hcop
  exact ⟨FDRep.of ρ, iso_of_agree i V ρ he, MonoidHom.ext fun g => Units.ext (ha g),
    extension_unique_up_to_iso i V ω ρ hu⟩

end DeterminantDescent

namespace LocalWeil

open DeterminantDescent

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]

/-- The unique extension in prop:general-determinant-descent is smooth
and irreducible. The restriction condition on the determinant already
forces its smoothness. -/
theorem determinant_descent (V : FDRep ℂ (W E)) (hs : smooth E V)
    (hi : Irreducible E V) (hinv : Invariant (inclusion F E) V)
    (ω : W F →* ℂˣ) (hω : ω.comp (inclusion F E) = determinantCharacter V)
    (hc : (Module.finrank F E).Coprime (Module.finrank ℂ V)) :
    ∃ T : FDRep ℂ (W F), smooth F T ∧ Irreducible F T ∧
      Nonempty (resRep (inclusion F E) T ≅ V) ∧ determinantCharacter T = ω ∧
      ∀ T' : FDRep ℂ (W F), Nonempty (resRep (inclusion F E) T' ≅ V) →
        determinantCharacter T' = ω → Nonempty (T' ≅ T) := by
  rw [← inclusion_range_index F E] at hc
  obtain ⟨ρ, ⟨he, ha⟩, hu⟩ := exists_unique_along (inclusion F E) V
    (inclusion_injective F E) hi.1 hi.2 hinv ω hω hc
  refine ⟨FDRep.of ρ, ?_, ?_, iso_of_agree (inclusion F E) V ρ he,
    MonoidHom.ext fun g => Units.ext (ha g), extension_unique_up_to_iso _ V ω ρ hu⟩
  · obtain ⟨T, hT⟩ := hs
    obtain ⟨A, hA⟩ := small_for_extension F E T
    refine ⟨A, ?_⟩
    intro g hg
    obtain ⟨htriv, hsmall⟩ := hA g hg
    have hfix : g • base F E = base F E := by
      change toClosureGroup F E g • base F E = _
      rw [htriv, one_smul]
    obtain ⟨h, rfl⟩ := (stabilizer_base F E g).mp hfix
    exact (he h).trans (hT _ (hsmall h rfl))
  · refine ⟨fun U hU => hi.1 U ?_, hi.2⟩
    intro h v hv
    rw [← he]
    exact hU (inclusion F E h) v hv

end LocalWeil
end
end GL3LLC
