import GL3LLC.FourierRelativeKummer
import GL3LLC.FourierWittEvaluation

/-!
# The automorphic comparison line

Combine the three factors of the recovered character, then pull
the twist back by the relative norm. This gives a lisse realization
of the whole automorphic expression even at inseparable parameters.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.Deformation

open AffineEtale LaurentEmbedding RankThree GodementJacquet Section17Supercuspidal
open CompactInducedLine WittPolar

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  (D : Deformation k) (e : ℂˣ →* B)

theorem xi_evaluation : Evaluable e D.xiFamily := by
  intro G
  have h0 : D.beta (origin k) ≠ 0 :=
    deformedBeta_ne_zero D.a D.m D.e D.l D.ha D.hm D.hpos D.hp (origin k)
  apply (((D.inducing_evaluation e G).mul (as_evaluation e D.B G)).mul
    (constant_evaluation (kummer D.m D.hp (D.beta (origin k)) h0) G e).inv).congr
  intro L _ _ _ y
  dsimp only [xiFamily]
  have h := D.relative_kummer L y
  change _ = e ((D.inducing y * asChar L (D.beta y) * (_)⁻¹ : ContinuousQuasiChar L⸨X⸩) _)
  rw [← h,ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.mul_apply,map_mul,map_mul]
  rw [← map_inv]
  rfl

theorem theta_line (ν : ContinuousQuasiChar k⸨X⸩) :
    Evaluable e (D.thetaFamily ν) := D.theta_evaluation e (D.xi_evaluation e) ν

theorem automorphic_line (ν : ContinuousQuasiChar k⸨X⸩)
    (G : k[X]⸨X⸩ˣ) (P : k[X]) (u : ℂˣ) :
    WeilLine (k := k) (fun _ _ _ _ y => e (D.autoValue ν y G P u)) :=
  D.auto_line e ν (D.theta_line e ν) G P u

variable [T2Space B]

theorem match_of_determinant_lines (hi : Function.Injective e)
    (hd : Evaluable e D.determinantFamily)
    (hs : ∀ ν, WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ)
    (hπ : IsSupercuspidal (rep I χ)) :
    D.initial.det = D.line (origin k) ∧ Match (laurentPsi k) (model I χ hπ).cls D.initial.cls :=
  D.match_specialize e hi hd (D.xi_evaluation e) (D.theta_line e) hs I χ ha hπ

end
end GL3LLC.Fourier.Deformation
