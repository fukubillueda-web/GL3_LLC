import GL3LLC.RankThreeCorrespondence

/-!
# Matching all twists from bounded conductors

The scalar condition fixes the determinant. A single unramified twist
therefore sends all candidate Weil classes into the same finite normalized
family. A failure of matching for every candidate would already be detected
at one common finite conductor bound.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Match the scalar action and all twists of conductor at most `d`. -/
def BoundedMatch (ψ : LocalAddCharData F) (d : ℕ) (a : AutoClass F) (r : WeilClass F) : Prop :=
  a.Scalar r.det ∧ ∀ ν : ContinuousQuasiChar F, (canonicalLocalQuasiCharData F ν).conductor ≤ d →
    ∀ s : ℂ, (r.twist ν).eps ψ s = (a.twist ν).eps ψ s

theorem BoundedMatch.mono {ψ : LocalAddCharData F} {d b : ℕ} {a : AutoClass F}
    {r : WeilClass F} (h : BoundedMatch ψ d a r) (hb : b ≤ d) : BoundedMatch ψ b a r :=
  ⟨h.1, fun ν hν => h.2 ν (hν.trans hb)⟩

theorem match_iff_forall_bounded (ψ : LocalAddCharData F) (a : AutoClass F) (r : WeilClass F) :
    Match ψ a r ↔ ∀ d, BoundedMatch ψ d a r := by
  constructor
  · exact fun h _ => ⟨h.1, fun ν _ => h.2 ν⟩
  · exact fun h => ⟨(h 0).1, fun ν => (h _).2 ν le_rfl⟩

/-- The trivial character is already in the smallest range, so the
untwisted factor determines the Swan conductor at every bound. -/
theorem BoundedMatch.swan {ψ : LocalAddCharData F} {d : ℕ} {a : AutoClass F}
    {r : WeilClass F} (h : BoundedMatch ψ d a r) (hψ : ψ.conductor = -1) :
    r.swan = a.swan := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  have h₁ : (canonicalLocalQuasiCharData F 1).conductor ≤ d :=
    (canonicalLocalQuasiCharData F 1).isConductor.minimal d (fun _ _ => rfl)
  have heps : ∀ s, R.cls.eps ψ s = a.eps ψ s := by
    simpa only [WeilClass.twist_one, AutoClass.twist_one] using h.2 1 h₁
  have he := artin_of_power F R.rep ψ hψ
    (GodementJacquet.central F a.out.rep ψ : ℂ) a.swan heps
  rw [R.swan_cls ψ, swan_of_irreducible F _ R.irr (by rw [R.dim]; decide),
    he, Nat.add_sub_cancel]

/-- Swan conductor is invariant under unramified twists of Weil classes. -/
theorem WeilClass.swan_unramified_twist (r : WeilClass F) (ψ : LocalAddCharData F)
    (ν : ContinuousQuasiChar F) (hu : ∀ u ∈ unitGroup F, ν u = 1) :
    (r.twist ν).swan = r.swan := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  have hν : unramified F (lift F ν) :=
    fun g hg => hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg)
  rw [← Weil.cls_twist, Weil.swan_cls _ ψ, Weil.swan_cls _ ψ,
    swan_of_irreducible F _ (R.twist ν).irr (by rw [(R.twist ν).dim]; decide),
    swan_of_irreducible F _ R.irr (by rw [R.dim]; decide)]
  exact congrArg (· - Module.finrank ℂ R.rep) (artin_unramified_twist F R.rep R.sm ψ _ hν)

/-- A finite normalized family suffices to pass from possibly different
matches at each bound to one class matching every twist. -/
theorem match_of_bounded (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (a : AutoClass F)
    (hf : Finite (NormalizedWeil π a.swan))
    (h : ∀ d : ℕ, ∃ r : WeilClass F, r.swan = a.swan ∧ BoundedMatch ψ d a r) :
    ∃ r : WeilClass F, Match ψ a r := by
  obtain ⟨r₀,_,h₀⟩ := h 0
  obtain ⟨ν,hu,_,hd⟩ := r₀.normalize ψ hψ π hπ
  let C := {r : WeilClass F // r.swan = a.swan ∧ a.Scalar r.det}
  haveI : Finite C := by
    let f : C → NormalizedWeil π a.swan := fun r =>
      ⟨r.val.twist ν, (r.val.swan_unramified_twist ψ ν hu).trans r.property.1, by
        rw [WeilClass.det_twist, AutoClass.scalar_unique r.property.2 h₀.1, ← WeilClass.det_twist]
        exact hd⟩
    exact Finite.of_injective f fun _ _ he =>
      Subtype.ext (WeilClass.twist_inj ν (congrArg Subtype.val he))
  by_contra! hn
  have hfail (r : C) : ∃ d, ¬ BoundedMatch ψ d a r.val :=
    not_forall.mp (mt (match_iff_forall_bounded ψ a r.val).mpr (hn r.val))
  choose b hb using hfail
  obtain ⟨d,hd⟩ := (Set.finite_range b).bddAbove
  obtain ⟨r,hs,hm⟩ := h d
  let x : C := ⟨r,hs,hm.1⟩
  exact hb x (hm.mono (hd (Set.mem_range_self x)))

/-- The Swan equality in the compactness argument can be read off from
the bounded identities themselves. -/
theorem match_of_bounded_twists (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (a : AutoClass F)
    (hf : Finite (NormalizedWeil π a.swan))
    (h : ∀ d : ℕ, ∃ r : WeilClass F, BoundedMatch ψ d a r) :
    ∃ r : WeilClass F, Match ψ a r := by
  apply match_of_bounded ψ hψ π hπ a hf
  intro d
  obtain ⟨r,hr⟩ := h d
  exact ⟨r,hr.swan hψ,hr⟩

end GL3LLC.RankThree
