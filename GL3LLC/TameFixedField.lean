import GL3LLC.TameSmallAction
import GL3LLC.WildNormal
import GL3LLC.WeilOpenNormal

/-!
# Killing an orbit of wild self-twists by a tame Galois extension

In the Weil action on a group of order three or nine, inertia has
cyclic image of order prime to three provided wild inertia acts trivially.
Passing to a normal subgroup of two-power index suffices to fix a
nonidentity element.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open Subgroup

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
  {X : Type} [CommGroup X] [Finite X]
  (hx : Nat.card X = 3 ∨ Nat.card X = 9) (hc : ∀ x : X, x^3 = 1)
  (a : W F →* MulAut X)
  (hs : ∃ S, ∀ g, small F S g → a g = 1)
  (hw : ∀ g : wildInertia F, a (wildMap F g) = 1)

include hchar hx hc hs hw

theorem tame_fixed_subgroup :
    ∃ N : Subgroup (W F), N.Normal ∧ (∃ k : ℕ, N.index = 2^k) ∧
      (∃ S, ∀ g, small F S g → g ∈ N) ∧ ∃ x : X, x ≠ 1 ∧ ∀ g ∈ N, a g x = x := by
  let b := a.rangeRestrict
  let r := b.comp (inertia F).subtype
  have hsur : Function.Surjective b := a.rangeRestrict_surjective
  obtain ⟨S,hS⟩ := hs
  have hsmall (g : W F) (hg : small F S g) : b g = 1 := Subtype.ext (hS g hg)
  have ho : openInertia F r.ker := ⟨S, fun g hg => hsmall g.val hg⟩
  have hle : wildInertia F ≤ r.ker := fun g hg => Subtype.ext (hw ⟨g,hg⟩)
  obtain ⟨u,m,hcop,hu,hgen⟩ := tame_generator F r.ker ho hle
  let c := r u
  have hct : ¬ 3 ∣ orderOf c := by
    have hd : orderOf c ∣ m := orderOf_dvd_of_pow_eq_one (by
      change (r u)^m = _
      rw [← map_pow]
      exact hu)
    rw [hchar] at hcop
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm) (h.trans hd)
  have hzp : ∀ g : inertia F, ∃ j : ℤ, r g = c ^ j := by
    intro g
    obtain ⟨j,k,hk,he⟩ := hgen g
    have hr : r k = 1 := hk
    exact ⟨j, by rw [he,map_mul,hr,mul_one,map_zpow]⟩
  have hn : (zpowers c).Normal := by
    have he : zpowers c = (inertia F).map b := by
      apply le_antisymm
      · exact zpowers_le.mpr ⟨u.val,u.property,rfl⟩
      · rintro _ ⟨g,hg,rfl⟩
        obtain ⟨j,hj⟩ := hzp ⟨g,hg⟩
        exact mem_zpowers_iff.mpr ⟨j,hj.symm⟩
    rw [he]
    exact (inertia_normal F).map b hsur
  obtain ⟨t,ht⟩ := (frobenius_degree F).1
  have hgen' (h : a.range) : ∃ i j : ℤ, h = b t ^ i * c ^ j := by
    obtain ⟨g,rfl⟩ := hsur h
    obtain ⟨i,w,hw',hg⟩ := exists_zpow_mul_inertia F t ht g
    obtain ⟨j,hj⟩ := hzp ⟨w,hw'⟩
    exact ⟨i,j,by rw [hg,map_mul,map_zpow,← hj]; rfl⟩
  obtain ⟨N,hN,hN',x,hx',hfix⟩ :=
    TameSmallAction.exists_fixed hx hc a.range c (b t) hct hn hgen'
  refine ⟨N.comap b, inferInstance, ?_, ⟨S,fun g hg => ?_⟩, x,hx',fun g hg => hfix (b g) hg⟩
  · rw [index_comap_of_surjective N hsur]
    exact TameSmallAction.index_two_power a.range hx N hN'
  · rw [mem_comap,hsmall g hg]
    exact N.one_mem

/-- A two-power Galois extension over which a nonidentity element is fixed. -/
theorem tame_fixed_field :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧
        ∃ x : X, x ≠ 1 ∧ ∀ g ∈ (inclusion F T).range, a g x = x := by
  obtain ⟨N,hN,⟨k,hk⟩,ho,hfix⟩ := tame_fixed_subgroup F hchar hx hc a hs hw
  obtain ⟨T,f,v,t,l,aT,e,d,hgal,hr,hd⟩ := exists_inclusion F N (by rw [hk]; positivity) ho
  exact ⟨T,f,v,t,l,aT,e,d,hgal,⟨k,hd.trans hk⟩,by rwa [hr]⟩

end GL3LLC.LocalWeil
