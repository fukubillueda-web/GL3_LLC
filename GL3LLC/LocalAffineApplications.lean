import GL3LLC.LocalAffineDetection
import GL3LLC.RelativeBoundary
import GL3LLC.FourierBoundaryExtension
import GL3LLC.AffineReducedLine

/-!
# Eliminating the remaining uses of density in the Fourier construction

The two vertical extension arguments need one point of the open.
For lifting coefficient reductions the relevant closed set is a subgroup.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil Geometry

noncomputable section

variable {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]

variable (χ : Character (genericPoint (Punctured k[X])) B) (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3]
  (y : k[X] →+* K) (g : W K⸨X⸩), recMap K⸨X⸩ g ∈ unitGroup K⸨X⸩ → χ.val (germ y g) = 1)

include h

theorem local_extend_vertical :
    ∃ L : Character (genericPoint (PowerSeries (k[X]))) B,
      L.pull (algebraMap (PowerSeries (k[X])) (Punctured k[X])) (genericPoint (Punctured k[X])) = χ := by
  obtain ⟨H,hH,he⟩ := Classical.generic_rank (k := k) (B := B) χ (Character.finite_range χ)
  obtain ⟨K,_,_,y,_,hn⟩ := AffineEtale.Local.open_point H hH (H.natDegree+1) (by omega)
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (y.comp Polynomial.C) 3 (by decide)
  apply Classical.purity (k := k) (B := B) χ (Character.finite_range χ)
  rw [← full_rank,he K y hn,full_rank]
  rintro _ ⟨g,hg,rfl⟩
  exact h _ _ g hg

end
end GL3LLC.Fourier.RelativeBasis

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData
variable [Finite k] [CharP k 3] [CharP K 3]

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
open Classical

theorem local_extend_vertical (χ : Character (genericPoint (Torus k)) B)
    (h : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      VerticalUnramified χ y) :
    ∃ L : Character (genericPoint k[X][X]) B,
      L.pull Polynomial.toLaurent (genericPoint (Torus k)) = χ := by
  obtain ⟨H,hH,he⟩ := generic_inertia χ χ.finite_range
  obtain ⟨K,_,_,y,_,hn⟩ := AffineEtale.Local.open_point H hH (H.natDegree+1) (by omega)
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (y.comp Polynomial.C) 3 (by decide)
  exact purity χ χ.finite_range ((he K y hn).mp (h K _))

end
end GL3LLC.Fourier.Geometry

open Filter Topology
open scoped Polynomial

namespace GL3LLC.Fourier.Geometry

open AffineEtale

variable (ι : ℂ ≃+* PadicAlgCl 2)
variable {k : Type} [Field k] [Finite k] [CharP k 3]
theorem local_affine_reduced_line {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →* ℂˣ) (hc : Continuous fun g => ι (χ g : ℂ))
    (V : Values k ℂˣ)
    (hr : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      V K y ∈ Set.range χ)
    (h : ∀ n : ℕ, ∃ L : Character (genericPoint k[X]) (ModGroup ι n),
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        reduce ι n (V K y) = L.value y) :
    ∃ φ : Loop (genericPoint k[X]) →* ℂˣ,
      Continuous (fun g => ι (φ g : ℂ)) ∧ Set.range φ ⊆ Set.range χ ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        V K y = φ (Loop.transport (path_exists _ (geometricPoint y)).some (frobenius y)) := by
  choose L hL using h
  let ψ : Character (genericPoint k[X]) (∀ n, ModGroup ι n) :=
    ⟨MonoidHom.pi (fun n => (L n).val), continuous_pi fun n => (L n).property⟩
  have hv (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :
      reductions ι (V K y) = ψ.value y := funext fun n => hL n K y
  have hs : IsClosed (Set.range ((reductions ι).comp χ)) := by
    apply IsCompact.isClosed
    exact isCompact_range (continuous_pi fun n => continuous_reduce ι n χ hc)
  have hsub : Set.range ψ.val ⊆ Set.range ((reductions ι).comp χ) := by
    let D := (((reductions ι).comp χ).range).comap ψ.val
    have hcom : commutator _ ≤ D := by
      intro g hg
      have he : ψ.val g = 1 := Abelianization.commutator_subset_ker ψ.val hg
      exact ⟨1, (map_one _).trans he.symm⟩
    rintro _ ⟨g,rfl⟩
    apply AffineEtale.Local.generate (1 : k[X]) one_ne_zero _ D (hs.preimage ψ.property) hcom _ g
    intro K _ _ y _ _ p
    letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (y.comp Polynomial.C) 3 (by decide)
    change ψ.val (Loop.transport p (frobenius y)) ∈ ((reductions ι).comp χ).range
    rw [← Character.value_eq ψ y p]
    obtain ⟨u, hu⟩ := hr K y
    exact ⟨u, (congrArg (reductions ι) hu).trans (hv K y)⟩
  choose s hs using (show ∀ g, ∃ u, reductions ι (χ u) = ψ.val g from
    fun g => hsub (Set.mem_range_self g))
  let φ : Loop (genericPoint k[X]) →* ℂˣ :=
    { toFun := fun g => χ (s g)
      map_one' := reductions_injective ι (by rw [hs, map_one, map_one])
      map_mul' := fun g h => reductions_injective ι (by
        rw [hs, map_mul (reductions ι), hs, hs, map_mul]) }
  refine ⟨φ, continuous_of_reductions ι φ ?_, ?_, ?_⟩
  · exact ψ.property.congr (fun g => (hs g).symm)
  · rintro _ ⟨g, rfl⟩
    exact ⟨s g, rfl⟩
  · intro K _ _ _ y
    apply reductions_injective ι
    exact (hv K y).trans (hs _).symm

end GL3LLC.Fourier.Geometry

