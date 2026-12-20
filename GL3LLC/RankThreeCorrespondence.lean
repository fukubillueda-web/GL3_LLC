import GL3LLC.UnramifiedCubicPairing
import GL3LLC.RankThreePrime

/-!
# Passing from prime Swan conductor to arbitrary supercuspidals

Conductor lowering takes place on the actual classes. In the unramified
cubic family the Swan exponent stays divisible by three for every twist.
Consequently a match cannot cross the two families.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {ψ : LocalAddCharData F} {a : AutoClass F} {r : WeilClass F}

theorem WeilClass.three_dvd_swan (r : WeilClass F) (hψ : ψ.conductor = -1)
    (h : r.number = 3) : 3 ∣ r.swan := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (weilEquiv F L hd hf).surjective ⟨r,h⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have he := congrArg Subtype.val hx
  have hs := (unramified_cubic_pairing F L hd hf ψ hψ ξ).2.2.2.1
  exact ⟨_, (congrArg WeilClass.swan he).symm.trans hs⟩

theorem AutoClass.three_dvd_swan (a : AutoClass F) (hψ : ψ.conductor = -1)
    (h : a.number = 3) : 3 ∣ a.swan := by
  obtain ⟨L,_,_,_,_,_,_,_,_,hd,hf⟩ := exists_unramified_cubic F
  obtain ⟨x,hx⟩ := (autoEquiv F L hd hf).surjective ⟨a,h⟩
  obtain ⟨ξ,rfl⟩ := orbit_surjective F L x
  have he := congrArg Subtype.val hx
  have hs := (unramified_cubic_pairing F L hd hf ψ hψ ξ).2.2.2.2
  exact ⟨_, (congrArg AutoClass.swan he).symm.trans hs⟩

theorem Match.unramified_iff (h : Match ψ a r) (hψ : ψ.conductor = -1) :
    a.number = 3 ↔ r.number = 3 := by
  constructor
  · intro ha
    by_contra hn
    obtain ⟨ν,_,hp⟩ := r.lower hψ hn
    rw [h.twisted_swan hψ ν] at hp
    exact hp ((a.twist ν).three_dvd_swan hψ (by rw [AutoClass.number_twist, ha]))
  · intro hr
    by_contra hn
    obtain ⟨ν,_,hp⟩ := a.lower hψ hn
    rw [← h.twisted_swan hψ ν] at hp
    exact hp ((r.twist ν).three_dvd_swan hψ (by rw [WeilClass.number_twist, hr]))

theorem unramified_unique (a : AutoClass F) (hψ : ψ.conductor = -1) (ha : a.number = 3) :
    ∃! r : WeilClass F, Match ψ a r := by
  let A : TameAuto F := ⟨a,(essentiallyTame_iff F _).mpr ha⟩
  let R := (BH.correspondence F).symm A
  have he : BH.correspondence F R = A := (BH.correspondence F).apply_symm_apply _
  refine ⟨R.val,(tame_match_iff ψ hψ a R).mpr (congrArg Subtype.val he.symm),?_⟩
  intro r h
  let S : TameWeil F := ⟨r,(essentiallyTame_iff F _).mpr ((h.unramified_iff hψ).mp ha)⟩
  have hu : BH.correspondence F S = A := Subtype.ext ((tame_match_iff ψ hψ a S).mp h).symm
  exact congrArg Subtype.val ((BH.correspondence F).injective (hu.trans he.symm))

/-- Existence on the entire automorphic side in mixed characteristic.
There is no count hypothesis. -/
theorem mixed_existence [CharZero F] (a : AutoClass F) (hψ : ψ.conductor = -1)
    (hψ₀ : CubicResidueData.NormalizedPsi F ψ) : ∃ r : WeilClass F, Match ψ a r := by
  by_cases h : a.number = 3
  · exact (unramified_unique a hψ h).exists
  exact mixed_ramified a hψ hψ₀ h

/-- From the two prime-Swan counts and the construction at those
conductors, deduce existence and uniqueness on all classes. -/
theorem correspondence_of_counts (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1)
    (exist : ∀ a : AutoClass F, ¬ 3 ∣ a.swan → ∃ r, Match ψ a r)
    (count : ∀ m : ℕ, ¬ 3 ∣ m →
      Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m) ∧
      Finite (NormalizedWeil π m)) :
    ∃! e : AutoClass F ≃ WeilClass F, (∀ a r, Match ψ a r ↔ e a = r) ∧
      ∀ a ν, e (a.twist ν) = (e a).twist ν := by
  have prime (m : ℕ) (hp : ¬ 3 ∣ m) := prime_correspondence ψ hψ π hπ m hp
    (fun a ha => exist a (ha.symm ▸ hp)) (count m hp).1 (count m hp).2
  have ha (a : AutoClass F) : ∃! r, Match ψ a r := by
    by_cases h : a.number = 3
    · exact unramified_unique a hψ h
    obtain ⟨ν,_,hp⟩ := a.lower hψ h
    obtain ⟨r,hr,hu⟩ := (prime _ hp).1 _ rfl
    refine ⟨r.twist ν⁻¹,by simpa only [AutoClass.twist_cancel] using hr.twist ν⁻¹,?_⟩
    intro t ht
    exact (WeilClass.twist_inj ν) (by
      change t.twist ν = (r.twist ν⁻¹).twist ν
      rw [WeilClass.twist_cancel_left]
      exact hu _ (ht.twist ν))
  have hr (r : WeilClass F) : ∃ a, Match ψ a r := by
    by_cases h : r.number = 3
    · let s : TameWeil F := ⟨r,(essentiallyTame_iff F _).mpr h⟩
      exact ⟨_,tame_matching ψ hψ s⟩
    obtain ⟨ν,_,hp⟩ := r.lower hψ h
    obtain ⟨a,k,_⟩ := (prime _ hp).2 _ rfl
    exact ⟨a.twist ν⁻¹,by simpa only [WeilClass.twist_cancel] using k.twist ν⁻¹⟩
  choose f hf using (fun a => (ha a).exists)
  have graph (a : AutoClass F) (r : WeilClass F) : Match ψ a r ↔ f a = r :=
    ⟨fun h => (ha a).unique (hf a) h, fun e => e ▸ hf a⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact ((graph a _).mpr h).unique_auto (hf b) hψ
    · intro r
      obtain ⟨a,h⟩ := hr r
      exact ⟨a,(graph a r).mp h⟩
  refine ⟨Equiv.ofBijective f hbij,⟨graph,fun a ν => (graph _ _).mp ((hf a).twist ν)⟩,?_⟩
  intro e he
  exact Equiv.ext fun a => (he.1 a _).mp (hf a)

end GL3LLC.RankThree
