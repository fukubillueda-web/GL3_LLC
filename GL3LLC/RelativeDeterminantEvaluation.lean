import GL3LLC.RelativeAdicEvaluation
import GL3LLC.RelativeTorus
import GL3LLC.FourierDeterminantFamilies
import GL3LLC.FourierAutomorphicLine

/-!
# Specialization via both determinant lines

Use the corestriction construction on the first determinant and the
tame symbol on the twisted second determinant. This gives the original
two-line proof of simultaneous determinant and epsilon comparison.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open AffineEtale LocalWeil WittPolar
open RankThree GodementJacquet CompactInducedLine Section17Supercuspidal

noncomputable section

variable {k K : Type} [Field k] [Field K]

namespace RelativeBasis

def diskEquiv (k : Type) [Field k] : k[X]⸨X⸩ ≃ₐ[k[X]⟦X⟧] Punctured k[X] :=
  IsLocalization.algEquiv (Submonoid.powers PowerSeries.X) _ _

theorem diskEquiv_specialize (y : k[X] →+* K) :
    (specialize y).comp (diskEquiv k).toRingEquiv.toRingHom = WittLift.map y := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : k[X]⟦X⟧))
  apply RingHom.ext
  intro p
  change specialize y (diskEquiv k (algebraMap k[X]⟦X⟧ k[X]⸨X⸩ p)) =
    WittLift.map y (algebraMap k[X]⟦X⟧ k[X]⸨X⸩ p)
  rw [AlgEquiv.commutes,specialize_apply,LaurentSeries.coe_algebraMap]
  ext i
  rw [WittLift.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split <;> simp

def toDisk (G : k[X]⸨X⸩ˣ) := Units.map (diskEquiv k).toRingEquiv.toRingHom.toMonoidHom G

theorem specialize_toDisk (y : k[X] →+* K) (G : k[X]⸨X⸩ˣ) :
    Units.map (specialize y).toMonoidHom (toDisk G) = specializeUnit y G :=
  Units.ext (DFunLike.congr_fun (diskEquiv_specialize y) (G : k[X]⸨X⸩))

end RelativeBasis

open RelativeBasis Geometry

variable [Finite k] [CharP k 3] {ι : ℂ ≃+* PadicAlgCl 2}

/-- A bounded family realized on the torus admits evaluation at every
invertible Laurent series on the parameter line. -/
theorem Geometry.DetLine.evaluable (L : DetLine ι k) (f : Fourier.Family k)
    (h : L.realizes .zero f) (c : ℕ)
    (hb : ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
      sw (f K y) ≤ c) (n : ℕ) :
    Evaluable (Geometry.reduce ι n) f := by
  intro G
  apply (evaluate_reduction ι (pullTorus L) (continuous_pullTorus L) f c hb (toDisk G) L.α
    (by
      intro K _ _ _ y w
      rw [pullTorus_germ]
      exact h K y w) n).congr
  intro K _ _ _ y
  rw [specialize_toDisk]

namespace Deformation

variable (D : Deformation k)

theorem determinant_evaluable (n : ℕ) : Evaluable (Geometry.reduce Geometry.Classical.coeff n) D.determinantFamily := by
  obtain ⟨L,_,hL,_,hb⟩ := determinant_families D 1
  exact L.evaluable _ hL (D.m / 3) (fun K _ _ _ y => (hb K y).2.2.2.2.1) n

theorem determinant_evaluable_all : Evaluable (reductions Geometry.Classical.coeff) D.determinantFamily := by
  intro G
  exact reductions_line Geometry.Classical.coeff _ (fun n => D.determinant_evaluable n G)

theorem epsilon_line (ν : ContinuousQuasiChar k⸨X⸩) (n : ℕ) :
    WeilLine (k := k) (fun _ _ _ _ y => Geometry.reduce Geometry.Classical.coeff n (D.weilValue ν y)) :=
  D.weil_line _ ν (D.determinant_evaluable n) (second_symbol_line D ν n)

set_option maxHeartbeats 800000 in
theorem match_by_evaluation
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ)
    (hπ : IsSupercuspidal (rep I χ)) :
    D.initial.det = D.line (origin k) ∧ Match (laurentPsi k) (model I χ hπ).cls D.initial.cls :=
  D.match_of_determinant_lines (reductions Geometry.Classical.coeff) (reductions_injective Geometry.Classical.coeff)
    D.determinant_evaluable_all
    (fun ν => reductions_line Geometry.Classical.coeff (D.secondValue ν) (second_symbol_line D ν)) I χ ha hπ

end Deformation
end
end GL3LLC.Fourier
