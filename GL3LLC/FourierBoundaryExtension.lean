import GL3LLC.FourierKummerPull
import Mathlib.FieldTheory.IsSepClosed

/-!
# Extending a finite character across the zero section

The classical inputs are generic base change for an open immersion,
purity on the regular affine plane and specialization on a henselian
trait. The inertia test can be made on the vertical Laurent fields.
We use this after a signed Kummer substitution.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData
variable [Finite k] [CharP k 3] [CharP K 3]

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]

/-- Strictly local generic trait on the zero section, after completion. -/
abbrev BoundaryField (k : Type) [Field k] := SeparableClosure (FractionRing k[X])

def boundaryPoint (k : Type) [Field k] : k[X] →+* BoundaryField k :=
  (algebraMap (FractionRing k[X]) (BoundaryField k)).comp (algebraMap _ _)

def GenericUnramified (χ : Character (genericPoint (Torus k)) B) : Prop :=
  let E := (BoundaryField k)⸨X⸩
  let u := puncture (boundaryPoint k) .zero
  ∀ g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
    χ.val (Loop.transport (path_exists _ (geometricPoint u)).some (galoisLoop u g)) = 1

def VerticalUnramified (χ : Character (genericPoint (Torus k)) B) (y : k[X] →+* K) : Prop :=
  ∀ g, recMap K⸨X⸩ g ∈ unitGroup K⸨X⸩ → χ.val (atGerm .zero y g) = 1

namespace Classical

/-- Deligne, SGA 4½, Théorèmes de finitude 1.1 and 1.9 for j from
the relative torus to the relative line. Use the permutation module
on the finite image over 𝔽₂. The rank of the degree-zero direct image
on the boundary counts inertia orbits. On a dense open it is constant
and commutes with passage to the vertical trait. -/
axiom generic_inertia {k : Type} [Field k] [Finite k] [CharP k 3]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (χ : Character (genericPoint (Torus k)) B) (hf : Set.Finite (Set.range χ.val)) :
    ∃ H : k[X], H ≠ 0 ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K), y H ≠ 0 →
        (VerticalUnramified χ y ↔ GenericUnramified χ)

/-- Purity of the branch locus for the normalization in the finite
cover. The only codimension-one point outside the torus is the
generic point of the zero section. Stacks 0BMB. -/
axiom purity {k : Type} [Field k] [Finite k] [CharP k 3]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (χ : Character (genericPoint (Torus k)) B) (hf : Set.Finite (Set.range χ.val))
    (h : GenericUnramified χ) :
    ∃ L : Character (genericPoint k[X][X]) B,
      L.pull Polynomial.toLaurent (genericPoint (Torus k)) = χ

/-- A finite local system on the plane restricted to the vertical
complete trait has the residue action. Stacks 04GK. -/
axiom trait {k K : Type} [Field k] [Field K] [Finite K]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    (L : Character (genericPoint k[X][X]) B) (hf : Set.Finite (Set.range L.val))
    (y : k[X] →+* K) (g : W K⸨X⸩)
    (hg : ord K⸨X⸩ (recMap K⸨X⸩ g : K⸨X⸩) = 1) :
    (L.pull Polynomial.toLaurent (genericPoint (Torus k))).val (atGerm .zero y g) =
      L.value (y.comp (Polynomial.evalRingHom 0))

end Classical

open Classical

theorem extend_vertical (χ : Character (genericPoint (Torus k)) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      VerticalUnramified χ y) :
    ∃ L : Character (genericPoint k[X][X]) B,
      L.pull Polynomial.toLaurent (genericPoint (Torus k)) = χ := by
  obtain ⟨H,hH,he⟩ := generic_inertia χ χ.finite_range
  obtain ⟨_,K,_,_,y,_,_,_⟩ := (chebotarev k H hH (geometricPoint (awayPoint H hH))).nonempty
  let a := algebraMap k[X] (Localization.Away H)
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero ((y.comp a).comp Polynomial.C) 3 (by decide)
  have hn : (y.comp a) H ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away H) H).map y).ne_zero
  exact purity χ χ.finite_range ((he K (y.comp a) hn).mp (h K _))

theorem unramified_section (χ : Character (genericPoint (Torus k)) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      VerticalUnramified χ y) :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        χ.val (atGerm .zero y (atParameter K)) = L.value y := by
  obtain ⟨L,rfl⟩ := extend_vertical χ h
  refine ⟨L.pull (Polynomial.evalRingHom 0) _,?_⟩
  intro K _ _ _ y
  rw [Character.value_pull]
  exact trait L L.finite_range y _ (atParameter_ord K)

end
end GL3LLC.Fourier.Geometry
