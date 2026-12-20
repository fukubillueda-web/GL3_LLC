import GL3LLC.LocalAffineTrace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.SpecificGroups.Cyclic
open Polynomial

namespace GL3LLC.AffineEtale.Local

variable {R : Type} [CommRing R] (x : Point R)

local instance loopGroup : IsTopologicalGroup (Loop x) where
  continuous_mul := by
    apply continuous_iInf_rng.mpr
    intro A
    apply continuous_induced_rng.mpr
    letI : TopologicalSpace (Equiv.Perm (Fiber x A)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber x A)) := ⟨rfl⟩
    exact ((Loop.continuous_app x A).comp continuous_fst).mul
      ((Loop.continuous_app x A).comp continuous_snd)
  continuous_inv := by
    apply continuous_iInf_rng.mpr
    intro A
    apply continuous_induced_rng.mpr
    letI : TopologicalSpace (Equiv.Perm (Fiber x A)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber x A)) := ⟨rfl⟩
    exact (Loop.continuous_app x A).inv

local instance loopDisconnected : TotallyDisconnectedSpace (Loop x) := by
  constructor
  intro S _ hs a ha b hb
  apply Path.ext
  intro A y
  letI : TopologicalSpace (Equiv.Perm (Fiber x A)) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fiber x A)) := ⟨rfl⟩
  have h := (hs.image _ (Loop.continuous_app x A).continuousOn).subsingleton
  exact Equiv.congr_fun (h ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩) y

theorem prime_quotient {G : Type*} [CommGroup G] [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, Nat.Prime (Nat.card (G ⧸ M)) := by
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  haveI : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  refine ⟨M, CommGroup.is_simple_iff_prime_card.mp ⟨?_⟩⟩
  intro S _
  let f := QuotientGroup.mk' M
  have h : (⊥ : Subgroup (G ⧸ M)).comap f = M := QuotientGroup.ker_mk' M
  have he : M ≤ S.comap f := by
    exact h.ge.trans (Subgroup.comap_mono bot_le)
  have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
  rcases he.eq_or_lt with e|e
  · exact Or.inl (hi (e.symm.trans h.symm))
  · exact Or.inr (hi (hM.2 _ e))

variable {k : Type} [Field k] [Finite k]

/-- Closed Frobenii in a principal open generate the abelianized group
topologically. No density of conjugacy classes is needed. -/
theorem generate (H : k[X]) (hH : H ≠ 0) (x : Point k[X])
    (D : Subgroup (Loop x)) (hc : IsClosed (D : Set (Loop x)))
    (ha : commutator (Loop x) ≤ D)
    (hv : ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K), Function.Surjective y → y H ≠ 0 →
      ∀ p : Path x (geometricPoint y), Loop.transport p (frobenius y) ∈ D) :
    ∀ g, g ∈ D := by
  intro g
  have he := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨D,hc⟩ : ClosedSubgroup (Loop x))
  change D = _ at he
  rw [he,Subgroup.mem_sInf]
  rintro N ⟨hN,hDN⟩
  by_contra hg
  have hcom := ha.trans hDN
  letI := Subgroup.Normal.of_commutator_le _ hcom
  let Q := Loop x ⧸ N
  letI : IsMulCommutative Q := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcom
  letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := mul_comm' }
  letI : DiscreteTopology Q := QuotientGroup.discreteTopology hN
  haveI : Finite Q := finite_of_compact_of_discrete
  haveI : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr fun h => hg (h.symm ▸ Subgroup.mem_top g)
  obtain ⟨M,hM⟩ := prime_quotient (G := Q)
  letI : TopologicalSpace (Q ⧸ M) := ⊥
  letI : DiscreteTopology (Q ⧸ M) := ⟨rfl⟩
  let α : Character x (Q ⧸ M) := ⟨(QuotientGroup.mk' M).comp (QuotientGroup.mk' N),
    Continuous.comp (f := QuotientGroup.mk' N) (g := QuotientGroup.mk' M)
      continuous_of_discreteTopology QuotientGroup.continuous_mk⟩
  have hu : α.val = 1 := by
    apply prime_detect hM rfl hH
    apply from_closed
    intro K _ _ y hy hy'
    obtain ⟨a⟩ := path_exists x (geometricPoint y)
    rw [Character.value_eq α y a]
    change QuotientGroup.mk' M ((QuotientGroup.mk' N) _) = _
    have hz : QuotientGroup.mk' N (Loop.transport a (frobenius y)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hDN (hv K y hy hy' a))
    rw [hz,map_one]
  have hsur : Function.Surjective α.val :=
    (QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective N)
  haveI : Subsingleton (Q ⧸ M) := by
    constructor
    intro a b
    obtain ⟨u,rfl⟩ := hsur a
    obtain ⟨v,rfl⟩ := hsur b
    rw [hu]
    rfl
  exact hM.ne_one (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩)

variable {B : Type*} [TopologicalSpace B] [CommGroup B] [T2Space B]

theorem detect (H : k[X]) (hH : H ≠ 0) (x : Point k[X])
    (χ ψ : Loop x →* B) (hc : Continuous χ) (hd : Continuous ψ)
    (he : ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K), Function.Surjective y → y H ≠ 0 →
      ∀ p : Path x (geometricPoint y),
        χ (Loop.transport p (frobenius y)) = ψ (Loop.transport p (frobenius y))) :
    χ = ψ := by
  have ha : commutator (Loop x) ≤ χ.eqLocus ψ := by
    intro u hu
    exact (show χ u = 1 from Abelianization.commutator_subset_ker χ hu).trans
      (show ψ u = 1 from Abelianization.commutator_subset_ker ψ hu).symm
  exact MonoidHom.ext (generate H hH x (χ.eqLocus ψ) (isClosed_eq hc hd) ha he)

end GL3LLC.AffineEtale.Local
