import GL3LLC.IwahoriTopology
import LanglandsFirstMainLemma.Delta.Elementary
import LanglandsFirstMainLemma.Lamprecht.FiniteDuality

/-!
# Transitivity of additive scaling

Apply finite additive duality on each fractional ideal. The coefficients
lie in one compact lattice, so a single coefficient works on all ideals.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AdditiveScale

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem on_lattice (ψ φ : LocalAddCharData F) (r : ℤ) (hr : r ≤ -φ.conductor) :
    ∃ c ∈ lattice F (-ψ.conductor + φ.conductor),
      ∀ x ∈ lattice F r, φ.character x = ψ.character (c * x) := by
  let q := -φ.conductor
  let M := -ψ.conductor
  have hψ : ord F ((1 : Fˣ) : F) = ((M + ψ.conductor : ℤ) : WithTop ℤ) := by simp [M]
  have hφ : ord F ((1 : Fˣ) : F) = ((q + φ.conductor : ℤ) : WithTop ℤ) := by simp [q]
  obtain ⟨a, ha⟩ := (lamprechtPairingLeft_bijective F ψ hr 1 hψ).surjective
    (lamprechtPairingLeft F φ hr 1 hφ
      (latticeQuotientMk F (sub_le_sub_left hr q) ⟨1, by simp [q]⟩))
  obtain ⟨c, rfl⟩ := latticeQuotientMk_surjective F (sub_le_sub_left hr M) a
  refine ⟨c, by simpa only [M, q, sub_neg_eq_add] using c.property, ?_⟩
  intro x hx
  have h := DFunLike.congr_fun ha.symm (latticeQuotientMk F hr ⟨x, hx⟩)
  apply Units.ext
  simpa only [lamprechtPairingLeft_apply, lamprechtPairing_mk_mk, Units.val_one, div_one,
    one_mul] using h

/-- Nontrivial continuous additive characters form one orbit under scaling. -/
theorem transitive (ψ φ : LocalAddCharData F) : ∃ c : Fˣ, φ = scaleAddCharData F ψ c := by
  let S : ℤ → Set F := fun r => {c | ∀ x ∈ lattice F r, φ.character x = ψ.character (c * x)}
  have hclosed (r : ℤ) : IsClosed (S r) := by
    simp only [S, Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq continuous_const (ψ.character.continuous.comp (continuous_id.mul continuous_const))
  have hcompact := IwahoriTopology.isCompact_lattice F (-ψ.conductor + φ.conductor)
  obtain ⟨c, _, hc⟩ := hcompact.inter_iInter_nonempty S hclosed (by
    intro t
    obtain ⟨r, hr⟩ := t.finite_toSet.bddBelow
    obtain ⟨c, hc, he⟩ := on_lattice F ψ φ (min r (-φ.conductor)) (min_le_right _ _)
    refine ⟨c, hc, Set.mem_iInter₂.mpr ?_⟩
    intro i hi x hx
    exact he x (lattice_antitone F ((min_le_left _ _).trans (hr hi)) hx))
  have he (x : F) : φ.character x = ψ.character (c * x) := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hx)
    exact Set.mem_iInter.mp hc r x ((mem_lattice F).mpr hr.le)
  have hc0 : c ≠ 0 := by
    intro hc0
    apply φ.character_ne_one
    exact ContinuousAddChar.ext fun x => by simpa [hc0] using he x
  let u := Units.mk0 c hc0
  refine ⟨u, ?_⟩
  have heq : φ.character = (scaleAddCharData F ψ u).character :=
    ContinuousAddChar.ext fun x => he x
  generalize scaleAddCharData F ψ u = φ' at heq ⊢
  cases φ with
  | mk f a hf =>
    cases φ' with
    | mk f' b hf' =>
      change f = f' at heq
      subst f'
      cases hf.unique hf'
      rfl

end GL3LLC.AdditiveScale
