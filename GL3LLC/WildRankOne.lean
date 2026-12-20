import GL3LLC.WildTwistAction
import GL3LLC.InvariantWildTwist
import GL3LLC.WildSelfTwist
import GL3LLC.TameFixedField
import GL3LLC.InduceSelfTwist
import GL3LLC.CubicInertiaDegree
import GL3LLC.WeilCyclicLowering

/-!
# A cyclic induction after tame restriction

We work with the self-twists of the restriction to wild inertia. Its
finite 3-group image supplies a nontrivial twist, and there are at most
nine. A tame extension of two-power degree fixes a twist. Its operator
then gives a self-twist of the whole restricted representation. The
kernel cuts out the totally ramified cyclic cubic inducing field.

This argument works for both primitive and imprimitive representations.
It does not require choosing the projective kernel field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open FiniteGaloisRepresentations SelfTwist CategoryTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : irreducibleOnWildInertia F V)
  (hd : Module.finrank ℂ V = 3)

local notation "j" => wildMap F
local notation "U" => resRep (wildMap F) V

include hw in
omit [CharP (ResidueField F) 3] in
/-- Restriction preserves wild irreducibility for degree prime to the residue characteristic. -/
theorem wild_restrict (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
    [Module.Finite F T] [Algebra.IsSeparable F T]
    (ht : ¬ residueCharacteristic F ∣ Module.finrank F T) :
    irreducibleOnWildInertia T (restrict F T V) := by
  refine ⟨fun L hL => hw.1 L ?_,hw.2⟩
  intro g hg v hv
  obtain ⟨h,hh⟩ := wildMap_lift F T ht ⟨g,hg⟩
  have hmem := hL h.val h.property v hv
  change V.ρ (inclusion F T (wildMap T h)) v ∈ L at hmem
  rw [hh] at hmem
  exact hmem

include hs hw hd

theorem wild_twists_card :
    (Nat.card (X U) = 3 ∨ Nat.card (X U) = 9) ∧ ∀ χ : X U, χ^3 = 1 := by
  have hU : Module.finrank ℂ U = 3 := hd
  have hpos : 0 < Module.finrank ℂ U := by omega
  letI := SelfTwist.fintype U hpos
  have hc (χ : X U) : χ^3 = 1 := by
    have h := pow_finrank U χ.val χ.property
    rw [hU] at h
    exact Subtype.ext h
  have hf : Set.Finite (Set.range (U).ρ) := by
    apply (finite_inertia_image F V hs).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨j p,p.val.property,rfl⟩
  have hp (g : wildInertia F) : ∃ k : ℕ, (U).ρ g ^ (3^k:ℕ) = 1 := by
    obtain ⟨S,hS⟩ := hs
    obtain ⟨k,hk⟩ := wild_power_small F g S
    rw [show residueCharacteristic F = 3 from ringChar.eq _ 3] at hk
    have he := hS _ hk
    rw [map_pow] at he
    exact ⟨k,he⟩
  obtain ⟨χ,hχ⟩ := exists_of_pgroup U hU
    (fun L hL => hw.1 _ fun g hg => hL ⟨g,hg⟩) hf hp
  have hnt : Nontrivial (X U) := ⟨χ,1,hχ⟩
  have hlow : 1 < Nat.card (X U) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hhigh : Nat.card (X U) ≤ 9 := by
    rw [Nat.card_eq_fintype_card]
    have h := SelfTwist.card_le U hpos
    rw [hU] at h
    exact h
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : IsPGroup 3 (X U) := fun x => ⟨1,by rw [pow_one,hc]⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp h3
  have hlt : k < 3 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  refine ⟨?_,hc⟩
  interval_cases k
  · rw [hk] at hlow; exact (lt_irrefl 1 hlow).elim
  · exact Or.inl hk
  · exact Or.inr hk

/-- A wild self-twist surviving the action of an open normal subgroup.
The field is Galois and its degree is a power of two. -/
theorem tame_selfTwist :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧
        ∃ μ : X (restrict F T V), ∃ g : inertia T, g ∈ wildInertia T ∧ μ.val g.val ≠ 1 := by
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  obtain ⟨hx,hc⟩ := wild_twists_card F V hs hw hd
  letI := SelfTwist.fintype U hw.2
  have hj := wildMap_injective F
  have hn := wildMap_normal F
  let a := conjugationAction j hj hn V
  obtain ⟨S,hS⟩ := hs
  obtain ⟨T,f,v,t,l,aT,u,d,hgal,⟨k,hk⟩,χ,hχ,hfix⟩ :=
    tame_fixed_field F hchar hx hc a
      ⟨S,fun g hg => conjugationAction_trivial j hj hn V hd g (hS g hg)⟩
      (conjugationAction_inner j hj hn V)
  have ht : ¬ residueCharacteristic F ∣ Module.finrank F T := by
    rw [hchar,hk]
    exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have fix (g : W F) (hg : g ∈ (inclusion F T).range) (p q : wildInertia F)
      (he : j q = g * j p * g⁻¹) : χ.val q = χ.val p := by
    have h : (a g χ).val q = χ.val p := conjugationAction_apply j hj hn V g χ p q he
    rwa [hfix g hg] at h
  obtain ⟨μ,hμ⟩ := extend_subgroup j hn (inclusion F T) (wildMap_le_inclusion F T ht) V hd
    (fun L hL => hw.1 _ fun g hg => hL ⟨g,hg⟩) χ fix
  refine ⟨T,f,v,t,l,aT,u,d,hgal,⟨k,hk⟩,μ,?_⟩
  by_contra! h
  apply hχ
  refine Subtype.ext (MonoidHom.ext fun p => ?_)
  obtain ⟨g,hg⟩ := wildMap_lift F T ht p
  exact (hμ p _ hg).symm.trans (h g.val g.property)


omit hs hw hd in
private theorem prime_of_power {n : ℕ} (h : ∃ k : ℕ, n = 2^k) : ¬ 3 ∣ n := by
  obtain ⟨k,rfl⟩ := h
  exact fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Rank-one induction for every rank-three representation irreducible
on wild inertia. The extension is constructed from a wild self-twist. -/
theorem wild_rank_one :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T)
      (M : Type) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra T M) (_ : ValuativeExtension T M)
      (_ : Module.Finite T M) (_ : IsGalois T M) (ξ : LocalQuasiCharData M),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧ Module.finrank T M = 3 ∧ residueDegree T M = 1 ∧
      Nonempty (restrict F T V ≅ induced T M ξ.character) ∧
      irreducibleOnWildInertia T (induced T M ξ.character) := by
  obtain ⟨T,f,v,t,l,a,u,d,hgal,hk,μ,g,hg,hμ⟩ := tame_selfTwist F V hs hw hd
  letI : CharP (ResidueField T) 3 :=
    CharP.of_ringHom_of_ne_zero (extensionResidueMap F T) 3 (by decide)
  let R := restrict F T V
  have hs' : smooth T R := smooth_restrict F T V hs
  have hw' : irreducibleOnWildInertia T R := wild_restrict F V hw T
    (by rw [show residueCharacteristic F = 3 from ringChar.eq _ 3]; exact prime_of_power hk)
  have hi' : Irreducible T R := ⟨fun L hL => hw'.1 _ fun y _ => hL y.val, hw'.2⟩
  have hne : μ ≠ 1 := by rintro rfl; exact hμ rfl
  obtain ⟨M,f',v',t',l',a',u',d',hgal',hdeg,hker⟩ := selfTwist_field T R hs' hd μ hne
  have hres := cubic_ramified_of_inertia T M hdeg g.val g.property (by
    rw [← hker,MonoidHom.mem_ker]; exact hμ)
  obtain ⟨ξ,⟨i⟩⟩ := induced_of_selfTwist T M hdeg R hs' hi' hd μ hker
  exact ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',canonicalLocalQuasiCharData M ξ,
    hk,hdeg,hres,⟨i⟩,wild_iso T _ _ i hw'⟩

/-- The conductor relation in the tame cyclic presentation, with the
actual lower ramification break of the cubic. -/
theorem wild_cyclic_conductor (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T)
      (M : Type) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra T M) (_ : ValuativeExtension T M)
      (_ : Module.Finite T M) (_ : IsGalois T M) (ξ : LocalQuasiCharData M),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧ Module.finrank T M = 3 ∧ residueDegree T M = 1 ∧
      Nonempty (restrict F T V ≅ induced T M ξ.character) ∧
      irreducibleOnWildInertia T (induced T M ξ.character) ∧
      ∃ b : ℕ, 0 < b ∧ PrimeCyclicExtension.IsLowerBreak T M b ∧ b < ξ.conductor-1 ∧
        ramificationIndex F T * swan F V = ξ.conductor-1 + 2*b := by
  obtain ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,⟨i⟩,hw'⟩ :=
    wild_rank_one F V hs hw hd
  exact ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,⟨i⟩,hw',
    cyclic_restriction_conductor F T M (ringChar.eq _ 3) (prime_of_power hk) hdeg hres
      ψ hψ V hs hw ξ i hw'⟩

/-- Weil lowering in the wild-irreducible case. -/
theorem wild_lowering (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ χ : ContinuousQuasiChar F, 0 < swan F (MonomialInduction.twist V (lift F χ)) ∧
      ¬ 3 ∣ swan F (MonomialInduction.twist V (lift F χ)) := by
  obtain ⟨T,_,_,_,_,_,_,_,_,M,_,_,_,_,_,_,_,_,ξ,hk,hdeg,hres,⟨i⟩,hw'⟩ :=
    wild_rank_one F V hs hw hd
  exact cyclic_lowering F T M (ringChar.eq _ 3) (prime_of_power hk) hdeg hres ψ hψ V hs hw ξ i hw'

end GL3LLC.LocalWeil
