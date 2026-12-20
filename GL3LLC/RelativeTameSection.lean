import GL3LLC.RelativeKummer
import GL3LLC.RelativeBoundary

/-!
# Tame character evaluation on the punctured disk

The signed, even-degree substitution kills inertia on every vertical
trait. The norm of its parameter is the target parameter, so the
restriction to the zero section has the required Frobenius values.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil MonomialInduction CubicInductionConstant WittPolar
open CubicResidueData LaurentConstants Geometry LaurentEmbedding

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B]

theorem tame_section (χ : Character (genericPoint (Punctured k[X])) B) (f : LocalCharacters k B)
    (he : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩),
      χ.val (germ y g) = f K y (recMap K⸨X⸩ g))
    (ht : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      ∀ u ∈ unitFiltration K⸨X⸩ 1, f K y u = 1) :
    ∃ L : Character (genericPoint k[X]) B,
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        f K y (parameterUnit K) = L.value y := by
  obtain ⟨n,hn,hv,hp,hkill⟩ := uniform_kummer χ (by
    intro K _ _ _ y g hg
    rw [he,ht _ _ _ hg])
  let P := χ.pull (substMap n hn (-1 : k[X]⟦X⟧) isUnit_one.neg
    (invertible_degree _ n hp)) (genericPoint (Punctured k[X]))
  have hP (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K) (g : W K⸨X⸩) :
      P.val (germ y g) =
        f K y (normUnits K⸨X⸩ (SymbolExtension K n hn) (recMap K⸨X⸩ g)) := by
    letI := symbol_separable K n hn hp
    exact (germ_kummer χ n hn hp y g).trans (by rw [he,recMap_inclusion]; rfl)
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

end
end GL3LLC.Fourier.RelativeBasis
