import GL3LLC.AffineArtinSchreier
import GL3LLC.FourierComparisonValues

/-!
# Specializing the two comparison identities

Starting from lissity of character evaluations and the second
determinant symbol, form the two lines on the affine parameter space.
Their values agree on the principal open and hence at the origin.
The elementary Artin–Schreier factor is constructed on its cover.
The geometric existence inputs are separated from this deduction.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier

open AffineEtale LaurentEmbedding RankThree GodementJacquet Section17Supercuspidal
open CompactInducedLine WittPolar

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]

abbrev Family (k : Type) [Field k] :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 3], (k[X] →+* K) → ContinuousQuasiChar K⸨X⸩

def Evaluable (e : ℂˣ →* B) (f : Family k) : Prop :=
  ∀ G : k[X]⸨X⸩ˣ, WeilLine (k := k)
    (fun K _ _ _ y => e (f K y (specializeUnit y G)))

namespace Deformation

variable (D : Deformation k) (e : ℂˣ →* B) (ν : ContinuousQuasiChar k⸨X⸩)

def determinantFamily : Family k := fun _ _ _ _ y => (D.fiber y).det

def xiFamily : Family k := fun _ _ _ _ y => D.xi y

def thetaFamily : Family k := fun _ _ _ _ y => D.theta ν y

def secondValue : Values k ℂˣ := fun L _ _ _ y =>
  secondLine (D.fiber y) (baseChange (y.comp Polynomial.C) ν) (parameterUnit L)

omit [T2Space B] in
theorem auto_line (ht : Evaluable e (D.thetaFamily ν))
    (G : k[X]⸨X⸩ˣ) (P : k[X]) (u : ℂˣ) :
    WeilLine (k := k) (fun _ _ _ _ y => e (D.autoValue ν y G P u)) := by
  apply (((WeilLine.constant (k := k) (e u)).mul (ht G).inv).mul (AS.trace_character P e)).congr
  intro K _ _ _ y
  dsimp only [autoValue,thetaFamily]
  rw [map_mul,map_mul,map_pow,map_inv]

omit [T2Space B] in
theorem weil_line (hd : Evaluable e D.determinantFamily)
    (hs : WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y))) :
    WeilLine (k := k) (fun _ _ _ _ y => e (D.weilValue ν y)) := by
  have hp : WeilLine (k := k) (fun L _ _ _ y => e ((D.fiber y).det (parameterUnit L))) := by
    apply (hd (constantSeries (parameterUnit k))).congr
    intro L _ _ _ y
    dsimp only [determinantFamily]
    rw [constantSeries_spec]
    have h : Units.map (WittLift.map (y.comp Polynomial.C)).toMonoidHom (parameterUnit k) =
        parameterUnit L := by
      apply Units.ext
      exact (LaurentConstants.map_single _ 1 1).trans (by rw [map_one];rfl)
    rw [h]
  apply (hs.mul (hp.mul ((WeilLine.constant (k := k) (e (ν (parameterUnit k)))).pow 3)).inv).congr
  intro K _ _ _ y
  dsimp only [secondValue,weilValue,determinantValue]
  rw [map_div,div_eq_mul_inv,ContinuousMonoidHom.mul_apply,
    ContinuousMonoidHom.pow_apply,baseChange_parameter,map_mul,map_pow,map_pow]

theorem determinant_specialize (hi : Function.Injective e)
    (hd : Evaluable e D.determinantFamily) (hx : Evaluable e D.xiFamily) :
    (D.fiber (origin k)).det = D.line (origin k) := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨G,hgen,hzero⟩ := D.determinant_comparison g
  have he := (hd (constantSeries g)).specialize (hx G) D.locus z hz
    (fun K _ _ _ y hy => congrArg e (hgen K y hy)) k (origin k)
  dsimp only [determinantFamily,xiFamily] at he
  rw [constantSeries_zero,hzero] at he
  exact hi he

theorem twist_specialize (hi : Function.Injective e)
    (hd : Evaluable e D.determinantFamily) (ht : Evaluable e (D.thetaFamily ν))
    (hs : WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ) :
    ∀ s : ℂ, LocalWeil.epsilon k⸨X⸩ ((D.fiber (origin k)).twist ν).rep (laurentPsi k) s =
      epsilon k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k) s := by
  obtain ⟨z,_,hz⟩ := D.open_nonempty
  obtain ⟨G,P,u,h⟩ := D.value_comparison ν
  have he := (D.weil_line e ν hd hs).specialize (D.auto_line e ν ht G P u) D.locus z hz
    (fun K _ _ _ y hy => congrArg e ((h K y).2.1 hy)) k (origin k)
  have h0 := ((h k (origin k)).2.2 I χ ha).mp (hi he)
  rw [show (origin k).comp Polynomial.C = RingHom.id k from eval_zero_constants,baseChange_id] at h0
  exact h0

theorem match_specialize (hi : Function.Injective e)
    (hd : Evaluable e D.determinantFamily) (hx : Evaluable e D.xiFamily)
    (ht : ∀ ν, Evaluable e (D.thetaFamily ν))
    (hs : ∀ ν, WeilLine (k := k) (fun K _ _ _ y => e (D.secondValue ν K y)))
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ) (ha : D.adapted (origin k) I χ)
    (hπ : IsSupercuspidal (rep I χ)) :
    D.initial.det = D.line (origin k) ∧ Match (laurentPsi k) (model I χ hπ).cls D.initial.cls := by
  rw [← D.fiber_zero]
  have hdet := D.determinant_specialize e hi hd hx
  refine ⟨hdet,?_,?_⟩
  · change (model I χ hπ).cls.Scalar (D.fiber (origin k)).det
    rw [hdet]
    exact model_scalar _ (D.positive _) (D.degree _) D.m (D.beta _) (D.xi _) I χ ha hπ
  intro ν s
  rw [← Auto.cls_twist,Auto.eps_cls _ _ (laurentPsi_conductor k)]
  exact D.twist_specialize e ν hi hd (ht ν) (hs ν) I χ ha s

end Deformation
end
end GL3LLC.Fourier
