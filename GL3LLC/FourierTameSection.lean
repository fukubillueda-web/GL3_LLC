import GL3LLC.FourierBoundaryExtension
import GL3LLC.FourierPacketFreeze
import GL3LLC.FourierCoefficientReduction

/-!
# Frobenius traces of tame-symbol lines

For a finite coefficient system, a common Kummer degree kills the
inertia at every finite point. Pull the system back by z = −vⁿ,
extend it on the whole relative affine line and restrict it to
the zero section. Evenness gives the uniformizer with the correct
sign in the norm computation. For nonintegral lines the constant
scalar is separated and restored at every precision.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Geometry
open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
noncomputable section

variable {k K : Type} [Field k] [Field K] [Finite K] {ι : ℂ ≃+* PadicAlgCl 2}

open CubicResidueData Classical
variable [Finite k] [CharP k 3] [CharP K 3]

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]
open LaurentConstants

/-- The local characters of a discrete coefficient system. -/
abbrev LocalCharacters (k : Type) [Field k] (B : Type*) [CommGroup B] :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → (K⸨X⸩ˣ →* B)

theorem tame_section (χ : Character (genericPoint (Torus k)) B) (f : LocalCharacters k B)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      χ.val (atGerm .zero y g) = f K y (recMap K⸨X⸩ g))
    (ht : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      ∀ u ∈ unitFiltration K⸨X⸩ 1, f K y u = 1) :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        f K y (parameterUnit K) = L.value y := by
  obtain ⟨n,hn,hv,hp,hkill⟩ := uniform_kummer χ (by
    intro K _ _ _ y g hg
    rw [he,ht _ _ _ hg])
  let P := χ.pull (kummerMap k n) (genericPoint (Torus k))
  have hP (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩) :
      P.val (atGerm .zero y g) =
        f K y (normUnits K⸨X⸩ (SymbolExtension K n hn) (recMap K⸨X⸩ g)) := by
    letI := symbol_separable K n hn hp
    exact (atGerm_kummer χ n hn hp y g).trans (by rw [he,recMap_inclusion]; rfl)
  obtain ⟨L,hL⟩ := unramified_section P (by
    intro K _ _ _ y g hg
    rw [hP]
    refine symbol_unramified_map K n hn hp (f K y) ?_ _ hg
    intro u hu
    obtain ⟨t,rfl⟩ := (reciprocity K⸨X⸩).1 u
    rw [← he K y t]
    exact hkill K y t hu)
  refine ⟨L,?_⟩
  intro K _ _ _ y
  rw [← hL K y,hP,atParameter_rec]
  exact (congrArg (f K y) (symbol_norm K n hn hv)).symm

def DetLine.reduced (L : DetLine ι k) (n : ℕ) :
    Character (genericPoint (Torus k)) (ModGroup ι n) :=
  ⟨(reduce ι n).comp L.χ,continuous_reduce ι n L.χ L.continuous⟩

theorem DetLine.symbol (L : DetLine ι k) (f : Fourier.Family k)
    (h : L.realizes .zero f)
    (ht : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      QuasiCharTrivialOnUnitFiltration K⸨X⸩ (f K y) 1) (n : ℕ) :
    WeilLine (k := k) (fun K _ _ _ y => reduce ι n (f K y (parameterUnit K))) := by
  have aux (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) :=
    exists_unramified_value K⸨X⸩ (parameterUnit K) (parameterUnit_ord K)
      (L.α ^ constDegree (y.comp Polynomial.C))
  choose μ hμ hv using aux
  let F : LocalCharacters k (ModGroup ι n) :=
    fun K _ _ _ y => (reduce ι n).comp (f K y / μ K y).toMonoidHom
  obtain ⟨M,hM⟩ := tame_section (L.reduced n) F (by
    intro K _ _ _ y g
    change reduce ι n (L.χ _) = reduce ι n (f K y _ / μ K y _)
    rw [← h K y g,value,mul_comm, mul_div_assoc]
    have hu := hμ K y _ ((mem_unitGroup_iff_ord_eq_zero _ _).mpr
      (Evaluation.unitPart_ord (recMap K⸨X⸩ g)))
    have he := congrArg (μ K y) (Evaluation.decompose (recMap K⸨X⸩ g))
    rw [map_mul,map_zpow,hu,mul_one,hv] at he
    rw [he,div_self',mul_one]) (by
    intro K _ _ _ y u hu
    change reduce ι n (f K y u / μ K y u) = 1
    rw [ht K y u hu,hμ K y _ (unitFiltration_le_unitGroup _ 1 hu),div_one,map_one])
  refine ⟨reduce ι n L.α,M,?_⟩
  intro K _ _ _ y
  rw [← hM K y,← map_pow]
  change _ = _ * reduce ι n (f K y _ / μ K y _)
  rw [hv,← map_mul,mul_div_cancel]

end
end GL3LLC.Fourier.Geometry
