import GL3LLC.FourierTameInduction
import GL3LLC.WeilNormalizingTwist

/-!
# Simple local Fourier transforms and smooth Weil actions

A subobject correspondence suffices to transfer irreducibility.
A nonzero smooth vector in an irreducible representation forces
smoothness. This applies to a vector killed by the nilpotent operator
in Grothendieck's monodromy theorem.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.Fourier

open LocalWeil MonomialInduction
noncomputable section
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (V : FDRep ℂ (W F))

theorem simple_of_subobjects (hi : Irreducible F V) (U : FDRep ℂ (W F))
    (e : Subrepresentation V.ρ ≃o Subrepresentation U.ρ)
    (hd : 0 < Module.finrank ℂ U) : Irreducible F U := by
  refine ⟨fun A hA => ?_,hd⟩
  let B : Subrepresentation U.ρ := ⟨A, fun g x hx => hA g x hx⟩
  obtain ⟨L,hL⟩ := e.surjective B
  have h : L = ⊥ ∨ L = ⊤ :=
    (hi.1 L.toSubmodule (fun g _ hx => L.apply_mem_toSubmodule g hx)).imp
      Subrepresentation.ext Subrepresentation.ext
  rcases h with rfl|rfl
  · rw [e.map_bot] at hL
    exact Or.inl (congrArg Subrepresentation.toSubmodule hL.symm)
  rw [e.map_top] at hL
  exact Or.inr (congrArg Subrepresentation.toSubmodule hL.symm)

open scoped Classical in
theorem smooth_of_vector (hi : Irreducible F V) (v : V) (hv : v ≠ 0)
    (S : Finset (AlgebraicClosure F)) (hS : ∀ g, small F S g → V.ρ g v = v) :
    smooth F V := by
  let A : Submodule ℂ V :=
    { carrier := {w | ∃ T, ∀ g, small F T g → V.ρ g w = w}
      zero_mem' := ⟨∅,fun _ _ => map_zero _⟩
      add_mem' := by
        rintro u w ⟨T,hT⟩ ⟨R,hR⟩
        refine ⟨T ∪ R,fun g hg => ?_⟩
        rw [map_add,hT g (small_mono F Finset.subset_union_left hg),
          hR g (small_mono F Finset.subset_union_right hg)]
      smul_mem' := by
        rintro c w ⟨T,hT⟩
        refine ⟨T,fun g hg => ?_⟩
        rw [map_smul,hT g hg] }
  have ha : A ≠ ⊥ := by
    intro he
    have hv' : v ∈ A := ⟨S,hS⟩
    exact hv (Submodule.mem_bot ℂ |>.mp (he ▸ hv'))
  have ht : A = ⊤ := by
    refine (hi.1 A ?_).resolve_left ha
    rintro s w ⟨T,hT⟩
    refine ⟨T.map s.val.toEquiv.toEmbedding,fun g hg => ?_⟩
    have hh := congrArg (V.ρ s) (hT _ (small_conj F s g T hg))
    rwa [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul,
      Module.End.mul_apply] at hh
  let b := Module.finBasis ℂ V
  have hb (i) : ∃ T, ∀ g, small F T g → V.ρ g (b i) = b i := by
    change b i ∈ A
    rw [ht]
    exact Submodule.mem_top
  choose T hT using hb
  refine ⟨Finset.univ.biUnion T,fun g hg => ?_⟩
  apply b.ext
  intro i
  exact hT i g (small_mono F (fun _ hz => Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _,hz⟩) hg)

theorem smooth_of_monodromy (hi : Irreducible F V)
    (N : Module.End ℂ V) (hn : IsNilpotent N) (S : Finset (AlgebraicClosure F))
    (hS : ∀ g, small F S g → ∀ v, N v = 0 → V.ρ g v = v) :
    smooth F V := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hi.2
  have hx : ¬ Function.Injective N := by
    intro hin
    obtain ⟨d,hd⟩ := hn
    have he : Function.Injective ⇑(N^d) := by
      rw [Module.End.coe_pow]
      exact hin.iterate _
    rw [hd] at he
    obtain ⟨x,y,hxy⟩ := exists_pair_ne V
    exact hxy (he rfl)
  rw [← LinearMap.ker_eq_bot, ← ne_eq] at hx
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  exact smooth_of_vector F V hi v hne S (fun g hg => hS g hg v hv)

theorem swan_unramified (hs : smooth F V) (ψ : LocalAddCharData F)
    (ν : W F →* ℂˣ) (hν : unramified F ν) :
    swan F (twist V ν) = swan F V := by
  have he : inertiaFixed F (twist V ν) = (inertiaFixed F V : Submodule ℂ V) := by
    apply Submodule.ext
    intro v
    change (∀ g, small F ∅ g → (ν g:ℂ) • V.ρ g v = v) ↔ (∀ g, small F ∅ g → V.ρ g v = v)
    apply forall_congr'
    intro g
    apply forall_congr'
    intro hg
    rw [hν g hg,Units.val_one,one_smul]
  rw [swan,swan,artin_unramified_twist F V hs ψ ν hν,finrank_twist,he]
  rfl

end
end GL3LLC.Fourier
