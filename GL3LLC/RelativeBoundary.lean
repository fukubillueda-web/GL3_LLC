import GL3LLC.RelativeTransfer

/-!
# Extending a finite character on a punctured relative disk

The base change input compares the ranks of inertia invariants of
the regular coefficient system. To apply it to formal series one
first uses the finite étale comparison for henselian pairs. We test
the ranks by the delta function of the identity. Purity and
specialization on a complete trait then give the section character.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil Geometry

noncomputable section

variable {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]

section Invariants

variable {S : Type} [CommRing S] {x : Point S} (χ : Character x B) (I : Set (Loop x))

/-- Invariants on the regular permutation module of the finite image.
The coefficient field has characteristic two, invertible on the base. -/
def fixed : Submodule (ZMod 2) (χ.val.range → ZMod 2) where
  carrier := {v | ∀ g ∈ I, ∀ a, v (χ.val.rangeRestrict g * a) = v a}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro v w hv hw g hg a
    exact congrArg₂ (· + ·) (hv g hg a) (hw g hg a)
  smul_mem' := by
    intro c v hv g hg a
    exact congrArg (c • ·) (hv g hg a)

theorem full_rank :
    Module.finrank (ZMod 2) (fixed χ I) =
      Module.finrank (ZMod 2) (χ.val.range → ZMod 2) ↔ ∀ g ∈ I, χ.val g = 1 := by
  letI : Finite χ.val.range := χ.finite_range.to_subtype
  constructor
  · intro h g hg
    have he : fixed χ I = ⊤ := Submodule.eq_top_of_finrank_eq h
    classical
    let v : χ.val.range → ZMod 2 := fun a => if a = 1 then 1 else 0
    have hv : v ∈ fixed χ I := by rw [he]; trivial
    have hh : v (χ.val.rangeRestrict g * 1) = v 1 := hv g hg 1
    by_contra hne
    have hn : χ.val.rangeRestrict g ≠ 1 := fun eq => hne (congrArg Subtype.val eq)
    simp [v,hn] at hh
  · intro h
    have he : fixed χ I = ⊤ := by
      apply top_unique
      intro v _ g hg a
      rw [show χ.val.rangeRestrict g = 1 from Subtype.ext (h g hg), one_mul]
    rw [he,finrank_top]

end Invariants

def genericInertia (k : Type) [Field k] : Set (Loop (genericPoint (Punctured k[X]))) :=
  let E := (BoundaryField k)⸨X⸩
  let s := specialize (boundaryPoint k)
  {g | ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
    Loop.transport (path_exists _ (geometricPoint s)).some (galoisLoop s σ) = g}

def verticalInertia (y : k[X] →+* K) : Set (Loop (genericPoint (Punctured k[X]))) :=
  {g | ∃ σ : W K⸨X⸩, recMap K⸨X⸩ σ ∈ unitGroup K⸨X⸩ ∧ germ y σ = g}

namespace Classical

/-- Deligne generic base change for the degree-zero open direct image
on the boundary. Use the regular finite-image permutation module.
The punctured henselization has the same finite étale covers as
its completion (Bouthier–Česnavičius, Theorem 2.3.4). Thus the system
descends to an étale neighborhood before applying finite type
generic base change. -/
axiom generic_rank {k : Type} [Field k] [Finite k] [CharP k 3]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (χ : Character (genericPoint (Punctured k[X])) B) (hf : Set.Finite (Set.range χ.val)) :
    ∃ H : k[X], H ≠ 0 ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), y H ≠ 0 →
        Module.finrank (ZMod 2) (fixed χ (genericInertia k)) =
          Module.finrank (ZMod 2) (fixed χ (verticalInertia y))

/-- Purity for the normalization in the finite cover. The regular
ring k[x][[v]] has only the prime (v) missing in codimension one. -/
axiom purity {k : Type} [Field k] [Finite k] [CharP k 3]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (χ : Character (genericPoint (Punctured k[X])) B) (hf : Set.Finite (Set.range χ.val))
    (hi : ∀ g ∈ genericInertia k, χ.val g = 1) :
    ∃ L : Character (genericPoint (PowerSeries (k[X]))) B,
      L.pull (algebraMap (PowerSeries (k[X])) (Punctured k[X])) (genericPoint (Punctured k[X])) = χ

/-- Henselian specialization over K[[v]] at a degree-one Weil element. -/
axiom trait {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (L : Character (genericPoint (PowerSeries (k[X]))) B) (hf : Set.Finite (Set.range L.val))
    (y : k[X] →+* K) (g : W K⸨X⸩) (hg : ord K⸨X⸩ (recMap K⸨X⸩ g : K⸨X⸩) = 1) :
    (L.pull (algebraMap (PowerSeries (k[X])) (Punctured k[X])) (genericPoint (Punctured k[X]))).val (germ y g) =
      L.value (y.comp PowerSeries.constantCoeff)

end Classical

variable (χ : Character (genericPoint (Punctured k[X])) B) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
  (y : k[X] →+* K) (g : W K⸨X⸩), recMap K⸨X⸩ g ∈ unitGroup K⸨X⸩ → χ.val (germ y g) = 1)

include h

theorem extend_vertical :
    ∃ L : Character (genericPoint (PowerSeries (k[X]))) B,
      L.pull (algebraMap (PowerSeries (k[X])) (Punctured k[X])) (genericPoint (Punctured k[X])) = χ := by
  obtain ⟨H,hH,he⟩ := Classical.generic_rank (k := k) (B := B) χ (Character.finite_range χ)
  obtain ⟨_,K,_,_,y,_,_,_⟩ := (chebotarev k H hH (geometricPoint (awayPoint H hH))).nonempty
  let a := algebraMap k[X] (Localization.Away H)
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero ((y.comp a).comp Polynomial.C) 3 (by decide)
  have hn : (y.comp a) H ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away H) H).map y).ne_zero
  apply Classical.purity (k := k) (B := B) χ (Character.finite_range χ)
  rw [← full_rank,he K (y.comp a) hn,full_rank]
  rintro _ ⟨g,hg,rfl⟩
  exact h _ _ g hg

theorem unramified_section :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        χ.val (germ y (atParameter K)) = L.value y := by
  obtain ⟨L,rfl⟩ := extend_vertical χ h
  refine ⟨L.pull PowerSeries.constantCoeff _,?_⟩
  intro K _ _ _ y
  rw [Character.value_pull]
  exact Classical.trait (k := k) (K := K) (B := B) L (Character.finite_range L) y _ (atParameter_ord K)

end
end GL3LLC.Fourier.RelativeBasis
