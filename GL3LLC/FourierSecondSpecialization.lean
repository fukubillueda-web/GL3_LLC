import GL3LLC.FourierAutomorphicLine
import GL3LLC.WeightedTwistDetection

/-!
# Specialization using just the determinant of the transform from zero

Use the known scalar character on the automorphic side to normalize
the second determinant at every point. The resulting expression is
the desired local constant on the open. Specialization gives the
twisted comparison weighted by the two scalar characters at t, and
large twists cancel this discrepancy.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open AffineEtale LaurentEmbedding LaurentEmbedding.Extension RankThree
open GodementJacquet Section17Supercuspidal Section17ClassicalDepth
open CompactInducedLine WittPolar

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

namespace Deformation

variable (D : Deformation k) (e : ℂˣ →* B)
  (ν : ContinuousQuasiChar k⸨X⸩)

theorem scalar_parameter :
    WeilLine (k := k) (fun L _ _ _ y => e (D.line y (parameterUnit L))) := by
  obtain ⟨G,_,h⟩ := D.relative_unit (parameterUnit k)
  apply (D.xi_evaluation e G).congr
  intro L _ _ _ y
  have he : Units.map (WittLift.map (y.comp Polynomial.C)).toMonoidHom (parameterUnit k) =
      parameterUnit L := by
    apply Units.ext
    exact (LaurentConstants.map_single _ 1 1).trans (by rw [map_one];rfl)
  dsimp only [xiFamily]
  rw [h L y,he]

variable {K : Type} [Field K] [Finite K] [CharP K 3]

def weighted (y : k[X] →+* K) :=
  D.weilValue ν y * (D.fiber y).det (parameterUnit K) / D.line y (parameterUnit K)

theorem weighted_line (hs : WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y))) :
    WeilLine (k := k) (fun _ _ _ _ y => e (D.weighted ν y)) := by
  apply ((hs.mul ((WeilLine.constant (k := k) (e (ν (parameterUnit k)))).pow 3).inv).mul
    (D.scalar_parameter e).inv).congr
  intro K _ _ _ y
  dsimp only [weighted,secondValue,weilValue,determinantValue]
  rw [ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.pow_apply,baseChange_parameter,
    map_div,map_mul,map_div,map_mul,map_pow,map_pow]
  rw [mul_comm (e ((D.fiber y).det _)),← div_div,div_mul_cancel,div_eq_mul_inv,div_eq_mul_inv]

variable [T2Space B]

theorem weighted_specialize (hi : Function.Injective e)
    (hs : WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ) :
    ∀ s : ℂ, ((D.fiber (origin k)).det (parameterUnit k) : ℂ) *
        LocalWeil.epsilon k⸨X⸩ ((D.fiber (origin k)).twist ν).rep (laurentPsi k) s =
      (D.line (origin k) (parameterUnit k) : ℂ) *
        epsilon k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k) s := by
  obtain ⟨G,P,u,h⟩ := D.auto_value ν
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  have hgen (L : Type) [Field L] [Finite L] [CharP L 3] (y : k[X] →+* L)
      (hy : y D.locus ≠ 0) : e (D.weighted ν y) = e (D.autoValue ν y G P u) := by
    obtain ⟨J,θ,ht,_⟩ := (D.exists_adapted y).2
    obtain ⟨hd,hm⟩ := D.match_on_open y hy
    obtain ⟨hπ,hmatch⟩ := hm J θ ht
    rw [weighted,hd,mul_div_cancel_right]
    apply congrArg e
    apply Units.ext
    rw [(D.weil_value ν y).2.2.2,((h L y).2 J θ ht).2]
    exact congrArg (fun u : ℂˣ => weightFactor L (D.S ν) * (u:ℂ))
      (central_of_match _ (laurentPsi_conductor L) (model J θ hπ) _ hmatch _)
  have ht := hi ((D.weighted_line e ν hs).specialize (D.automorphic_line e ν G P u)
    D.locus z hz hgen k (origin k))
  change D.weighted ν (origin k) = D.autoValue ν (origin k) G P u at ht
  rw [weighted,div_eq_iff_eq_mul] at ht
  have he := congrArg Units.val ht
  obtain ⟨hP,hv⟩ := (h k (origin k)).2 I χ ha
  have hw := D.twisted_swan ν (origin k)
  simp only [Units.val_mul,(D.weil_value ν (origin k)).2.2.2,hv,
    show (origin k).comp Polynomial.C = RingHom.id k from eval_zero_constants,
    baseChange_id] at he hw hP
  rw [mul_assoc,mul_assoc,mul_right_inj' (weightFactor_ne_zero _ _),mul_comm,mul_comm
    (central _ _ _ : ℂ)] at he
  intro s
  rw [weil_factor,hw,epsilon,hP,← mul_assoc,← mul_assoc,he]

theorem model_swan (y : k[X] →+* K) (I : Subgroup (Group3 K⸨X⸩))
    (χ : I →* ℂˣ) (ha : D.adapted y I χ) (hπ : IsSupercuspidal (rep I χ)) :
    (model I χ hπ).cls.swan = D.m := by
  rw [Auto.swan_cls _ (laurentPsi K) (laurentPsi_conductor K)]
  have hi : IsInduced I χ (rep I χ) := ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl⟩
  have hB : ord K⸨X⸩ (D.beta y) = ↑(-(D.m : ℤ)) :=
    (deformed_specialization D.a D.m D.e D.l D.c D.ha D.hm D.hpos D.hp D.he D.hml D.hl y).1
  exact AutomorphicCubic.model_swan K⸨X⸩ (Extension (D.t y) (D.positive y))
    (cubic_degree _ _ (D.degree y)) (residue _ _) (uniformizer _ _) (uniformizer_isUniformizer _ _)
    (laurentPsi K) (laurentPsi_conductor K) D.m (by have := D.hpos; omega)
    (identify _ _ (D.beta y)) hB (D.xi y) I χ ha _ hi hπ (ringChar.eq _ 3) D.hp

theorem match_of_second_line (hi : Function.Injective e)
    (hs : ∀ ν, WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ)
    (hπ : IsSupercuspidal (rep I χ)) :
    D.initial.det = D.line (origin k) ∧ Match (laurentPsi k) (model I χ hπ).cls D.initial.cls := by
  rw [← D.fiber_zero]
  apply match_of_weighted_twists _ (laurentPsi_conductor k) (ringChar.eq _ 3)
    (model I χ hπ).cls (D.fiber (origin k)).cls (D.line (origin k))
    (model_scalar _ (D.positive _) (D.degree _) D.m (D.beta _) (D.xi _) I χ ha hπ)
    (by rw [D.model_swan _ _ _ ha hπ];exact D.hp) (parameterUnit k)
  intro ν s
  rw [← Weil.cls_twist,← Auto.cls_twist,Weil.eps_cls,Auto.eps_cls _ _ (laurentPsi_conductor k)]
  exact D.weighted_specialize e ν hi (hs ν) I χ ha s

end Deformation
end
end GL3LLC.Fourier
