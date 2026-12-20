import GL3LLC.FourierCoefficientReduction
import GL3LLC.AffineFiniteImage

/-!
# Lifting lines from all coefficient reductions

Closed Frobenius values detect containment in any closed subset of
the coefficient group. The simultaneous reductions of the given
compact image form such a subset. Injectivity lifts the product
character, and the congruence radii yield continuity of the lift.
-/

open Filter Topology
open scoped Polynomial

namespace GL3LLC.Fourier.Geometry

open AffineEtale

variable (ι : ℂ ≃+* PadicAlgCl 2)

/-- Continuity for the chosen 2-adic coefficients can be checked
one discrete reduction at a time. -/
theorem continuous_of_reductions {X : Type*} [TopologicalSpace X] (f : X → ℂˣ)
    (h : Continuous fun x => reductions ι (f x)) :
    Continuous (fun x => ι (f x : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn : ι (f x : ℂ) ≠ 0 := (map_ne_zero ι).mpr (f x).ne_zero
  have hp := norm_pos_iff.mpr hn
  obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one (div_pos hε hp) (by norm_num : (1/2 : ℝ) < 1)
  have hc : Continuous (fun y => reduce ι n (f y)) := (continuous_apply n).comp h
  have he : ∀ᶠ y in 𝓝 x, reduce ι n (f y) = reduce ι n (f x) :=
    hc.continuousAt.preimage_mem_nhds ((isOpen_discrete {reduce ι n (f x)}).mem_nhds rfl)
  filter_upwards [he] with y hy
  have hxy := ((reduce_eq_iff ι n _ _).mp hy).trans hlt
  rw [div_sub_one hn, norm_div, div_lt_div_iff_of_pos_right hp] at hxy
  exact (dist_eq_norm _ _).trans_lt hxy

variable {k : Type} [Field k] [Finite k] [CharP k 3]

/-- Membership in a closed set can be checked on Frobenius values.
We apply density on D(1) and transport to the generic base point. -/
theorem character_range_subset {B : Type*} [CommGroup B] [TopologicalSpace B]
    (ψ : Character (genericPoint k[X]) B) (S : Set B) (hs : IsClosed S)
    (hv : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      ψ.value y ∈ S) :
    Set.range ψ.val ⊆ S := by
  letI : IsIntegrallyClosed k[X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let H : k[X] := 1
  have hH : H ≠ 0 := one_ne_zero
  let u := geometricPoint (awayPoint H hH)
  obtain ⟨q⟩ := path_exists (genericPoint k[X]) (u.over k[X])
  have den := (Loop.transport q).surjective.denseRange.comp
    ((open_surjective H hH).denseRange.comp
      (chebotarev k H hH u).denseRange_val (Loop.continuous_restrict k[X] u))
        (Loop.continuous_transport q)
  rintro _ ⟨g, rfl⟩
  apply den.induction_on (p := fun h => ψ.val h ∈ S) g (hs.preimage ψ.property)
  rintro ⟨_, K, hK, hfin, y, -, p, rfl⟩
  let f := y.comp (algebraMap k[X] (Localization.Away H))
  letI : CharP K 3 := CharP.of_ringHom_of_ne_zero (f.comp Polynomial.C) 3 (by decide)
  simp only [Function.comp_apply, Loop.restrict_transport, restrict_frobenius]
  have h := hv K f
  rw [Character.value_eq ψ f (q.trans (p.over k[X]))] at h
  exact h

/-- Lift the compatible Frobenius values through all congruence
quotients. Compactness keeps the lifted monodromy in the specified
coefficient image. No compatibility choices among the reduced
characters are required. -/
theorem affine_reduced_line {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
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
    apply character_range_subset ψ _ hs
    intro K _ _ _ y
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
