import GL3LLC.LocalWeil

/-!
# Irreducible Weil representations and inertia

The inertia fixed space is stable under the whole Weil group. When inertia
acts trivially, all lifts of Frobenius act by the same operator, so an
eigenline of that operator is stable. This proves the fixed-space assertion
in the conductor conventions of `GL3_local.tex`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Inertia fixes every root of unity of order prime to the residue characteristic. -/
def inertia : Subgroup (W F) where
  carrier := {g | small F ∅ g}
  one_mem' := ⟨fun _ _ => rfl, by simp⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨fun z hz => ?_, by simp⟩
    change g.val (h.val z) = z
    rw [hh.1 z hz, hg.1 z hz]
  inv_mem' := by
    intro g hg
    refine ⟨fun z hz => ?_, by simp⟩
    change g.val.symm z = z
    exact g.val.symm_apply_eq.mpr (hg.1 z hz).symm

theorem mem_inertia (g : W F) : g ∈ inertia F ↔ small F ∅ g := Iff.rfl

instance inertia_normal : (inertia F).Normal where
  conj_mem g hg s := by
    rw [mem_inertia] at hg ⊢
    simpa only [inv_inv] using small_conj F s⁻¹ g ∅ (by simpa using hg)

/-- All lifts of arithmetic Frobenius in the Weil group. -/
def frobeniusLifts : Set (W F) :=
  {g | ∀ z, unramifiedRoot F z → g.val z = z ^ residueCard F}

theorem closure_frobeniusLifts : Subgroup.closure (frobeniusLifts F) = ⊤ :=
  Subgroup.closure_preimage_eq_top
    {g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F |
      ∀ z, unramifiedRoot F z → g z = z ^ residueCard F}

theorem inv_mul_mem_inertia {s t : W F} (hs : s ∈ frobeniusLifts F)
    (ht : t ∈ frobeniusLifts F) : s⁻¹ * t ∈ inertia F := by
  refine ⟨fun z hz => ?_, by simp⟩
  change s.val.symm (t.val z) = z
  rw [ht z hz, ← hs z hz, AlgEquiv.symm_apply_apply]

variable (V : FDRep ℂ (W F))

/-- A nonzero Weil representation with no proper nonzero invariant subspace. -/
def Irreducible : Prop :=
  (∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    0 < Module.finrank ℂ V

/-- The subspace of vectors fixed by inertia. -/
def inertiaFixed : Submodule ℂ V where
  carrier := {v | ∀ g : W F, small F ∅ g → V.ρ g v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hv hw g hg => by rw [map_add, hv g hg, hw g hg]
  smul_mem' := fun a _ hv g hg => by rw [map_smul, hv g hg]

theorem mem_inertiaFixed (v : V) :
    v ∈ inertiaFixed F V ↔ ∀ g : W F, small F ∅ g → V.ρ g v = v := Iff.rfl

theorem inertiaFixed_eq_invariants :
    inertiaFixed F V = Representation.invariants (V.ρ.comp (inertia F).subtype) := by
  apply Submodule.ext
  intro v
  exact ⟨fun hv g => hv g.val g.property, fun hv g hg => hv ⟨g, hg⟩⟩

theorem inertiaFixed_stable (g : W F) (v : V) (hv : v ∈ inertiaFixed F V) :
    V.ρ g v ∈ inertiaFixed F V := by
  rw [inertiaFixed_eq_invariants] at hv ⊢
  exact Representation.le_comap_invariants V.ρ (inertia F) g hv

/-- Trivial inertia gives a single operator for the generators. -/
private theorem exists_generator_action (hfix : inertiaFixed F V = ⊤) :
    ∃ s : W F, ∀ t ∈ frobeniusLifts F, V.ρ t = V.ρ s := by
  by_cases h : (frobeniusLifts F).Nonempty
  · obtain ⟨s, hs⟩ := h
    refine ⟨s, fun t ht => LinearMap.ext fun v => ?_⟩
    have hv : v ∈ inertiaFixed F V := hfix.symm ▸ Submodule.mem_top
    have heq := congrArg (V.ρ s) (hv _ (inv_mul_mem_inertia F hs ht))
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at heq
  · exact ⟨1, fun t ht => (h ⟨t, ht⟩).elim⟩

private theorem line_of_generator_action (v : V) (hv : v ≠ 0)
    (hgen : ∀ s ∈ frobeniusLifts F, V.ρ s v ∈ ℂ ∙ v) (g : W F) :
    V.ρ g v ∈ ℂ ∙ v := by
  have hg : g ∈ Subgroup.closure (frobeniusLifts F) := by
    rw [closure_frobeniusLifts]
    exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hgen s hs
  | one => simp
  | mul s t _ _ hs ht =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
    rw [map_mul, Module.End.mul_apply, ← ha, map_smul]
    exact Submodule.smul_mem _ _ hs
  | inv s _ hs =>
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
    have heq := congrArg (V.ρ s⁻¹) ha
    rw [map_smul, Representation.inv_self_apply] at heq
    have hne : a ≠ 0 := by
      intro h
      rw [h, zero_smul] at heq
      exact hv heq.symm
    exact Submodule.mem_span_singleton.mpr ⟨a⁻¹, (inv_smul_eq_iff₀ hne).mpr heq.symm⟩

/-- An irreducible Weil representation of dimension greater than one has
no nonzero vector fixed by inertia. -/
theorem inertiaFixed_eq_bot (h : Irreducible F V) (hdim : 1 < Module.finrank ℂ V) :
    inertiaFixed F V = ⊥ := by
  rcases h.1 _ (inertiaFixed_stable F V) with hbot | htop
  · exact hbot
  obtain ⟨s, hs⟩ := exists_generator_action F V htop
  letI : Nontrivial V := Module.finrank_pos_iff.mp h.2
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (V.ρ s)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hgen : ∀ t ∈ frobeniusLifts F, V.ρ t v ∈ ℂ ∙ v := by
    intro t ht
    rw [hs t ht]
    exact Submodule.mem_span_singleton.mpr ⟨a, hv.apply_eq_smul.symm⟩
  have hstable : ∀ g w, w ∈ ℂ ∙ v → V.ρ g w ∈ ℂ ∙ v := by
    intro g w hw
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul]
    exact Submodule.smul_mem _ _ (line_of_generator_action F V v hv.2 hgen g)
  rcases h.1 _ hstable with hzero | hfull
  · exact (hv.2 (Submodule.span_singleton_eq_bot.mp hzero)).elim
  have hdim' : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv.2
  rw [hfull, finrank_top] at hdim'
  exact (hdim.ne hdim'.symm).elim

end
end GL3LLC.LocalWeil
