import GL3LLC.WeilConductorLowering
import GL3LLC.CyclicRegularInduction

/-!
# Unramified cubic induction and the regular character orbit

The kernel of every nontrivial unramified cubic character is the image of
the Weil group of any fixed unramified cubic extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory EpsilonPower

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Irreducibility is invariant under isomorphism of Weil representations. -/
theorem irreducible_iso (V V' : FDRep ℂ (W F)) (i : V ≅ V') (hi : Irreducible F V) :
    Irreducible F V' := by
  let e := FDRep.isoToLinearEquiv i
  refine ⟨?_, by rw [← e.finrank_eq]; exact hi.2⟩
  intro U hU
  have h (g : W F) (v : V) (hv : v ∈ U.comap e.toLinearMap) :
      V.ρ g v ∈ U.comap e.toLinearMap := by
    have h' := hU g (e v) hv
    rw [FDRep.Iso.conj_ρ i] at h'
    change e (V.ρ g (e.symm (e v))) ∈ U at h'
    rwa [e.symm_apply_apply] at h'
  have hinj := Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
  rcases hi.1 _ h with h' | h'
  · exact Or.inl (hinj (by rw [h', Submodule.comap_bot, LinearEquiv.ker]))
  · exact Or.inr (hinj (by rw [h', Submodule.comap_top]))

/-- Comparing full epsilon factors recovers the Artin conductor. -/
theorem artinConductor_iso (ψ : LocalAddCharData F) (V V' : FDRep ℂ (W F))
    (hs : smooth F V) (hs' : smooth F V') (i : V ≅ V') :
    artinConductor F V = artinConductor F V' := by
  have he := exponent_recovery F (m := (artinConductor F V : ℤ) +
      (Module.finrank ℂ V : ℤ) * ψ.conductor) (n := (artinConductor F V' : ℤ) +
      (Module.finrank ℂ V' : ℤ) * ψ.conductor) (b := (central F V' ψ : ℂ))
      (central F V ψ).ne_zero (epsilon_iso F V V' hs hs' i ψ)
  rw [(FDRep.isoToLinearEquiv i).finrank_eq] at he
  omega

theorem swan_iso (ψ : LocalAddCharData F) (V V' : FDRep ℂ (W F))
    (hs : smooth F V) (hs' : smooth F V') (hi : Irreducible F V)
    (i : V ≅ V') (hr : 1 < Module.finrank ℂ V) :
    swan F V = swan F V' := by
  have he := (FDRep.isoToLinearEquiv i).finrank_eq
  rw [swan_of_irreducible F V hi hr,
    swan_of_irreducible F V' (irreducible_iso F V V' i hi) (he ▸ hr),
    artinConductor_iso F ψ V V' hs hs' i, he]

/-- A Frobenius character of exact order three cuts out an unramified cubic. -/
theorem exists_unramified_cubic :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra F L) (_ : ValuativeExtension F L)
      (_ : Module.Finite F L) (_ : IsGalois F L),
      Module.finrank F L = 3 ∧ residueDegree F L = 3 := by
  obtain ⟨μ,hμ,hu,hc⟩ := exists_unramified_cube F
  have hidx : μ.ker.index = 3 := by
    have hle : μ.range ≤ rootsOfUnity 3 ℂ := by
      rintro _ ⟨x,rfl⟩
      rw [mem_rootsOfUnity, ← MonoidHom.pow_apply, hc, MonoidHom.one_apply]
    have hdv := Subgroup.card_dvd_of_le hle
    rw [(Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity] at hdv
    rw [Subgroup.index_ker]
    exact ((Nat.dvd_prime Nat.prime_three).mp hdv).resolve_left
      fun h => hμ (MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h))
  obtain ⟨L,f,v,t,l,a,u,d,hgal,hker,hdeg⟩ := exists_inclusion F μ.ker
    (by rw [hidx]; decide) ⟨∅, fun g hg => hu g hg⟩
  have hL := hdeg.trans hidx
  have h : inertia F ≤ (inclusion F L).range := by rw [hker]; exact fun g hg => hu g hg
  exact ⟨L,f,v,t,l,a,u,d,hgal,hL,cubic_unramified_of_inertia F L hL h⟩

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L]

/-- For a fixed unramified cubic extension, the rank-three irreducibles
with three unramified self-twists are precisely its regular inductions. -/
theorem unramified_orbit (hdeg : Module.finrank F L = 3) (hres : residueDegree F L = 3)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
    (hd : Module.finrank ℂ V = 3) :
    Nat.card (unramifiedTwists F V) = 3 ↔
      ∃ ξ : ContinuousQuasiChar L, Regular F L ξ ∧ Nonempty (V ≅ induced F L ξ) := by
  constructor
  · intro h
    obtain ⟨μ,hμ,hu⟩ := (unramifiedTwists_three F V hd).mp h
    have hc := SelfTwist.pow_finrank V μ.val μ.property
    rw [hd] at hc
    have hk := unramified_cube_inclusion F L hres μ.val hu hc
    have hle : (inclusion F L).range ≤ μ.val.ker := by
      rintro _ ⟨g,rfl⟩
      exact DFunLike.congr_fun hk g
    have hidx := Subgroup.relIndex_mul_index hle
    rw [selfTwist_index F V hd μ hμ, inclusion_range_index F L, hdeg] at hidx
    have hker : μ.val.ker = (inclusion F L).range :=
      le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) hle
    obtain ⟨ξ,⟨i⟩⟩ := induced_of_selfTwist F L hdeg V hs hi hd μ hker
    exact ⟨ξ, regular_of_irreducible_induced F L ξ (irreducible_iso F V _ i hi), ⟨i⟩⟩
  · rintro ⟨ξ,_,⟨i⟩⟩
    rw [unramifiedTwists_iso F V _ i]
    exact unramifiedTwists_induced F L hdeg hres ξ

end GL3LLC.LocalWeil
