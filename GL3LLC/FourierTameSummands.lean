import GL3LLC.FourierInduction
import GL3LLC.FourierParameter
import GL3LLC.ArtinBlocks
import Mathlib.RepresentationTheory.Maschke

/-!
# The tame summands at the origin

A single unramified twist makes the image of an induced character finite.
Maschke's theorem then splits all invariant subspaces before untwisting.
The Artin exponent and the dimension of the fixed space of inertia are
both additive in a splitting. The total dimension formula gives additivity
of the Swan conductor, so every summand of a tame induction is tame.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction EpsilonPower CubicResidueData

noncomputable section

section Splitting

variable {G : Type} [Group G] (V : FDRep ℂ G) (μ : G →* ℂˣ)

/-- Scalar twists preserve invariant spaces, so Maschke applied to the
finite group of twisted operators gives a complement for the original action. -/
private theorem twist_complement (hf : Set.Finite (Set.range (twist V μ).ρ))
    (U : Subrepresentation V.ρ) :
    ∃ B : Subrepresentation V.ρ, IsCompl U.toSubmodule B.toSubmodule := by
  classical
  let j : G →* (Module.End ℂ V)ˣ := (twist V μ).ρ.toHomUnits
  let H := j.range
  have hh : Set.Finite (H : Set (Module.End ℂ V)ˣ) := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn hf
    rintro _ ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  letI : Fintype H := hh.fintype
  let ρ : Representation ℂ H V := (Units.coeHom _).comp H.subtype
  let U' : Subrepresentation ρ :=
    ⟨U.toSubmodule, fun h x hx => by
      obtain ⟨g, rfl⟩ := j.rangeRestrict_surjective h
      exact U.toSubmodule.smul_mem (μ g : ℂ) (U.apply_mem_toSubmodule g hx)⟩
  obtain ⟨B, hB⟩ := exists_isCompl U'
  refine ⟨⟨B.toSubmodule, fun g x hx => ?_⟩, ?_⟩
  · exact (B.toSubmodule.smul_mem_iff (μ g).ne_zero).mp
      (B.apply_mem_toSubmodule (j.rangeRestrict g) hx)
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨congrArg Subrepresentation.toSubmodule hB.inf_eq_bot,
    congrArg Subrepresentation.toSubmodule hB.sup_eq_top⟩

private theorem sub_twist_finite (hf : Set.Finite (Set.range (twist V μ).ρ))
    (U : Subrepresentation V.ρ) :
    Set.Finite (Set.range (twist (FDRep.of U.toRepresentation) μ).ρ) := by
  letI : Finite (Set.range (twist V μ).ρ) := hf
  let f := fun a : Set.range (twist V μ).ρ =>
    (twist (FDRep.of U.toRepresentation) μ).ρ a.property.choose
  apply (Set.finite_range f).subset
  rintro _ ⟨g, rfl⟩
  let a : Set.range (twist V μ).ρ := ⟨_, Set.mem_range_self g⟩
  exact ⟨a, LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun a.property.choose_spec v.val)⟩

private theorem split_equivariant (U B : Subrepresentation V.ρ)
    (h : IsCompl U.toSubmodule B.toSubmodule) :
    ∃ T : V ≃ₗ[ℂ] (U.toSubmodule × B.toSubmodule),
      ∀ g v, T (V.ρ g v) = (U.toRepresentation g (T v).1, B.toRepresentation g (T v).2) := by
  let e := Submodule.prodEquivOfIsCompl _ _ h
  refine ⟨e.symm, fun g v => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [e.symm_apply_apply, LinearEquiv.symm_apply_eq]
  change V.ρ g (w.1.val + w.2.val) = V.ρ g w.1.val + V.ρ g w.2.val
  rw [map_add]

private theorem split_trace (A B : FDRep ℂ G) (T : V ≃ₗ[ℂ] (A × B))
    (hT : ∀ g v, T (V.ρ g v) = (A.ρ g (T v).1, B.ρ g (T v).2)) (g : G) :
    LinearMap.trace ℂ _ (V.ρ g) =
      LinearMap.trace ℂ _ (A.ρ g) + LinearMap.trace ℂ _ (B.ρ g) := by
  have he : T.conj (V.ρ g) = (A.ρ g).prodMap (B.ρ g) := by
    apply LinearMap.ext
    intro w
    change T (V.ρ g (T.symm w)) = (A.ρ g w.1, B.ρ g w.2)
    rw [hT, T.apply_symm_apply]
  rw [← LinearMap.trace_conj' (V.ρ g) T, he, LinearMap.trace_prodMap']

end Splitting

section Conductors

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F))

private theorem sub_smooth (hs : smooth F V) (U : Subrepresentation V.ρ) :
    smooth F (FDRep.of U.toRepresentation) := by
  obtain ⟨S, hS⟩ := hs
  exact ⟨S, fun g hg => LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (hS g hg) v.val)⟩

variable (A B : FDRep ℂ (W F)) (T : V ≃ₗ[ℂ] (A × B))
    (hT : ∀ g v, T (V.ρ g v) = (A.ρ g (T v).1, B.ρ g (T v).2))

include hT in
private theorem split_inertia :
    Module.finrank ℂ (inertiaFixed F V) =
      Module.finrank ℂ (inertiaFixed F A) + Module.finrank ℂ (inertiaFixed F B) := by
  have hI : (inertiaFixed F V).map T.toLinearMap =
      (inertiaFixed F A).prod (inertiaFixed F B) := by
    apply Submodule.ext
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    rw [Submodule.mem_map_equiv, T.symm_apply_apply, Submodule.mem_prod,
      mem_inertiaFixed, mem_inertiaFixed, mem_inertiaFixed]
    constructor
    · intro hx
      have he (g : W F) (hg : small F ∅ g) : (A.ρ g (T x).1, B.ρ g (T x).2) = T x := by
        rw [← hT, hx g hg]
      exact ⟨fun g hg => congrArg Prod.fst (he g hg),
        fun g hg => congrArg Prod.snd (he g hg)⟩
    · rintro ⟨ha, hb⟩ g hg
      apply T.injective
      rw [hT, ha g hg, hb g hg]
  let e : (inertiaFixed F A).prod (inertiaFixed F B) ≃ₗ[ℂ]
      (inertiaFixed F A × inertiaFixed F B) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ((T.ofSubmodules _ _ hI).trans e).finrank_eq.trans Module.finrank_prod

include hT in
private theorem split_artin (hs : smooth F V) (ha : smooth F A) (hb : smooth F B)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0) :
    artinConductor F V = artinConductor F A + artinConductor F B := by
  have he (s : ℂ) : (central F V ψ : ℂ) * power F (artinConductor F V) s =
      ((central F A ψ : ℂ) * (central F B ψ : ℂ)) *
        power F ((artinConductor F A : ℤ) + artinConductor F B) s := by
    have h := Full.artin_sum V A B hs ha hb T hT ψ s
    simp only [epsilon, hψ, mul_zero, add_zero] at h
    rw [h, mul_mul_mul_comm, power, power, power, Int.cast_add, add_mul,
      Complex.cpow_add _ _ (Full.residue_ne_zero F)]
  exact_mod_cast exponent_recovery F (central F V ψ).ne_zero he

/-- Induction from a totally ramified field of degree prime to the
residue characteristic sends a tame line to a representation of Swan zero.
The unramified case contributes one inertia invariant. -/
theorem tame_induced_swan (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E] (hr : residueDegree F E = 1)
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F E)
    (τ : ContinuousQuasiChar E) (hτ : QuasiCharTrivialOnUnitFiltration E τ 1) :
    swan F (induced F E τ) = 0 := by
  let χ := canonicalLocalQuasiCharData E τ
  obtain ⟨ψ, hψ⟩ := exists_conductor_neg_one F
  have hc := χ.isConductor.minimal 1 hτ
  have ha := artin_induced_of_residueDegree_one F E hr ψ χ
  rw [hψ, tame_trace_conductor F E ht ψ hψ, mul_neg_one] at ha
  change swan F (induced F E χ.character) = 0
  rw [swan, induced_inertia_finrank F E hr χ, induced_finrank]
  split <;> omega

end Conductors

variable (k : Type) [Field k] [Finite k] [CharP k 3]

local notation "F" => k⸨X⸩

private theorem exact_total (V : FDRep ℂ (W F)) (hs : smooth F V)
    (μ : W F →* ℂˣ) (hu : unramified F μ)
    (hf : Set.Finite (Set.range (twist V μ).ρ)) :
    Module.finrank ℂ V + swan F V =
      artinConductor F V + Module.finrank ℂ (inertiaFixed F V) := by
  obtain ⟨h, h'⟩ := total_rank k standardPsi0 standard_ne_one V hs μ hu hf
  exact h.symm.trans h'

/-- A common finite-image normalization yields a decomposition into
smooth irreducibles with additive traces, dimensions and Swan conductors. -/
theorem summands_of_finite_twist (V : FDRep ℂ (W F)) (hs : smooth F V)
    (μ : W F →* ℂˣ) (hu : unramified F μ)
    (hf : Set.Finite (Set.range (twist V μ).ρ)) :
    ∃ l : List (FDRep ℂ (W F)),
      (∀ U ∈ l, smooth F U ∧ Irreducible F U) ∧
      (∀ g, LinearMap.trace ℂ _ (V.ρ g) =
        (l.map (fun U => LinearMap.trace ℂ _ (U.ρ g))).sum) ∧
      (l.map (fun U : FDRep ℂ (W F) => Module.finrank ℂ U)).sum = Module.finrank ℂ V ∧
      (l.map (swan F)).sum = swan F V := by
  classical
  generalize hn : Module.finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases subsingleton_or_nontrivial V with h0 | hpos
    · refine ⟨[], by simp, ?_, by rw [← hn, Module.finrank_zero_of_subsingleton]; rfl, ?_⟩
      · intro g
        rw [Subsingleton.elim (V.ρ g) 0, map_zero]
        rfl
      have hz := split_artin F V V V (LinearEquiv.ofSubsingleton _ _)
        (fun g v => Subsingleton.elim _ _) hs hs hs _ (dt_conductor k standardPsi0 standard_ne_one)
      change 0 = swan F V
      rw [swan, show artinConductor F V = 0 by omega, Nat.zero_sub]
    by_cases hi : Irreducible F V
    · refine ⟨[V], ?_, ?_, ?_, ?_⟩ <;> simp [hs, hi, hn]
    have hproper : ∃ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! h
      exact hi ⟨fun U hU => or_iff_not_imp_left.mpr (h U hU), Module.finrank_pos⟩
    obtain ⟨P, hP, h0, htop⟩ := hproper
    let U : Subrepresentation V.ρ := ⟨P, hP⟩
    obtain ⟨B, hB⟩ := twist_complement V μ hf U
    obtain ⟨T, hT⟩ := split_equivariant V U B hB
    let A' := FDRep.of U.toRepresentation
    let B' := FDRep.of B.toRepresentation
    have hsmA := sub_smooth F V hs U
    have hsmB := sub_smooth F V hs B
    have hfA := sub_twist_finite V μ hf U
    have hfB := sub_twist_finite V μ hf B
    have hBtop : B.toSubmodule ≠ ⊤ := by
      intro he
      exact h0 (by simpa only [he, inf_top_eq] using hB.inf_eq_bot)
    obtain ⟨l, hl, hltr, hld, hls⟩ :=
      ih _ ((Submodule.finrank_lt htop).trans_eq hn) A' hsmA hfA rfl
    obtain ⟨r, hr, hrtr, hrd, hrs⟩ :=
      ih _ ((Submodule.finrank_lt hBtop).trans_eq hn) B' hsmB hfB rfl
    have hd : Module.finrank ℂ V = Module.finrank ℂ A' + Module.finrank ℂ B' :=
      T.finrank_eq.trans Module.finrank_prod
    refine ⟨l ++ r, ?_, ?_, ?_, ?_⟩
    · intro W hW
      exact (List.mem_append.mp hW).elim (hl W) (hr W)
    · intro g
      rw [List.map_append, List.sum_append, ← hltr, ← hrtr]
      exact split_trace V A' B' T hT g
    · rw [List.map_append, List.sum_append, hld, hrd]
      exact hd.symm.trans hn
    rw [List.map_append, List.sum_append, hls, hrs]
    have ha := split_artin F V A' B' T hT hs hsmA hsmB _
      (dt_conductor k standardPsi0 standard_ne_one)
    have hi' := split_inertia F V A' B' T hT
    have he := exact_total k V hs μ hu hf
    rw [ha, hi', hd] at he
    have heA := exact_total k A' hsmA μ hu hfA
    have heB := exact_total k B' hsmB μ hu hfB
    omega

/-- The contribution induced from the tame germ at the origin is a
sum of tame irreducibles of total rank equal to the induction degree. -/
theorem tame_induced_summands (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E] (hr : residueDegree F E = 1)
    (ht : ¬ 3 ∣ Module.finrank F E) (τ : ContinuousQuasiChar E)
    (hτ : QuasiCharTrivialOnUnitFiltration E τ 1) :
    ∃ l : List (FDRep ℂ (W F)),
      (∀ V ∈ l, smooth F V ∧ Irreducible F V ∧ swan F V = 0) ∧
      (∀ g, LinearMap.trace ℂ _ ((induced F E τ).ρ g) =
        (l.map (fun V => LinearMap.trace ℂ _ (V.ρ g))).sum) ∧
      (l.map (fun V : FDRep ℂ (W F) => Module.finrank ℂ V)).sum = Module.finrank F E := by
  obtain ⟨μ, hu, hf⟩ := finite_twist_induced F E τ
  obtain ⟨l, hl, htr, hd, hs⟩ := summands_of_finite_twist k _ (smooth_induced F E τ) μ hu hf
  have ht' : ¬ residueCharacteristic F ∣ Module.finrank F E := by
    rwa [show residueCharacteristic F = 3 from ringChar.eq _ 3]
  rw [tame_induced_swan F E hr ht' τ hτ] at hs
  refine ⟨l, ?_, htr, hd.trans (induced_finrank F E τ)⟩
  intro V hV
  exact ⟨(hl V hV).1, (hl V hV).2,
    List.sum_eq_zero_iff.mp hs _ (List.mem_map_of_mem hV)⟩

end

end GL3LLC.Fourier
