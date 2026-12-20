import GL3LLC.AutomorphicCharacterModel

/-!
# The even core sum for adapted cubic types

The Fourier support inside the inducing subgroup is indexed by the
sum-zero plane. On these representatives the two linear phases cancel,
leaving the quadratic trace. Its normalized sum is the one-variable
Gaussian in `eq:general-automorphic-core`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriDeterminantPhase CubicResidueData CubicTwistResidue AutomorphicGaussian
open scoped Classical

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

/-- The representative `1 + π^h diag(z)` for a point of the plane. -/
def coreRep (h : ℕ) (hh : 0 < h) (z : Plane (ResidueField F)) : Group3 F :=
  IwahoriCosets.rep F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
    (pow_mem F E hdeg hres pi hpi h) z.val

@[simp]
theorem coreRep_val (h : ℕ) (hh : 0 < h) (z : Plane (ResidueField F)) :
    (coreRep F E hdeg hres pi hpi h hh z).val =
      1 + emb F E hdeg hres pi hpi ((pi : E) ^ h) * IwahoriDigits.diag F z.val := rfl

theorem coreRep_mem (h : ℕ) (hh : 0 < h) (z : Plane (ResidueField F)) :
    coreRep F E hdeg hres pi hpi h hh z ∈ U F (h : ℤ) (by omega) :=
  IwahoriCosets.rep_mem F _ _ _ _ _

theorem coreRep_mem_plane (h : ℕ) (hh : 0 < h) (z : Plane (ResidueField F)) :
    coreRep F E hdeg hres pi hpi h hh z ∈ planeGroup F E hdeg hres pi hpi h hh :=
  rep_mem_K F _ _ _ _ z

theorem coreRep_sep (h : ℕ) (hh : 0 < h) (z w : Plane (ResidueField F))
    (hzw : (coreRep F E hdeg hres pi hpi h hh z)⁻¹ *
      coreRep F E hdeg hres pi hpi h hh w ∈ U F ((h : ℤ) + 1) (by omega)) :
    z = w := by
  have hord : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  let g := coreRep F E hdeg hres pi hpi h hh w
  have hu := IwahoriDigits.exists_unique_emb_digit F E hdeg hres pi hpi _ hord (g.val - 1)
    (coreRep_mem F E hdeg hres pi hpi h hh w)
  apply Subtype.ext
  apply hu.unique
  · exact (rep_inv_mul_mem_iff F (h : ℤ) (by omega) _ (pow_mem F E hdeg hres pi hpi h)
      z.val g).mp hzw
  · rw [show g.val = _ from coreRep_val F E hdeg hres pi hpi h hh w,
      add_sub_cancel_left, sub_self]
    intro i j
    simp

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)

include htype in
theorem coreRep_cover (hchar : residueCharacteristic F = 3)
    (h : ℕ) (hh : 0 < h) (he : m = 2 * h) (g : Group3 F)
    (hgU : g ∈ U F (h : ℤ) (by exact_mod_cast hh)) (hgI : g ∈ I) :
    ∃ z : Plane (ResidueField F),
      (coreRep F E hdeg hres pi hpi h hh z)⁻¹ * g ∈
        U F ((h : ℤ) + 1) (add_pos (by exact_mod_cast hh) zero_lt_one) := by
  have hg := intersection_mem_K F E hdeg hres pi hpi hchar h hh I
    (htype.2.2 h hh he).1 g hgI hgU
  exact (mem_K F _ _ _ _ g).mp hg

private theorem cancel_linear (u v w : F) :
    (ψ.character (u + v) : ℂ) *
      ((ψ.character (u - w) : ℂ)⁻¹ * (ψ.character v : ℂ)⁻¹) = (ψ.character w : ℂ) := by
  have he : ψ.character (u + v) * ((ψ.character (u - w))⁻¹ * (ψ.character v)⁻¹) =
      ψ.character w := by
    rw [show u + v = w + ((u - w) + v) by ring, ContinuousAddChar.map_add_eq_mul,
      ContinuousAddChar.map_add_eq_mul, ← mul_inv, mul_inv_cancel_right]
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using congrArg Units.val he

variable (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E c)

include htype hm hβ hc hx in
/-- On each representative the determinant twist and the linear part of
the inducing character cancel against the Fourier phase. -/
theorem core_summand (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
    (h : ℕ) (he : m = 2 * h) (hlt : 3 * (ν.conductor - 1) < m)
    (z : Plane (ResidueField F)) :
    let b := embUnit F E hdeg hres pi hpi x
    let y := coreRep F E hdeg hres pi hpi h (by omega) z
    let a := (commonResidue F E hdeg hres).symm
      (residueMap E (leadingUnit E pi hpi m β hβ))
    (ψ.character (b.val * (y.val - 1)).trace : ℂ) * coefficient F I χ ν y⁻¹ =
      basePsi F ψ hψ ((a / 2) *
        (z.val 0 * z.val 1 + z.val 1 * z.val 2 + z.val 2 * z.val 0)) := by
  have hh : 0 < h := by omega
  subst m
  intro b y a
  obtain ⟨hK, hq⟩ := (htype.2.2 h hh rfl).2
  have hy := coreRep_mem_plane F E hdeg hres pi hpi h hh z
  have hX : InIwahoriPower F (h : ℤ) (y.val - 1) :=
    coreRep_mem F E hdeg hres pi hpi h hh z
  have hd := det_phase_even F ψ ν c hc h hlt _ hX (Matrix.GeneralLinearGroup.det y)
    (by rw [add_sub_cancel]; rfl)
  rw [coefficient_inv F I χ ν y (hK hy), hq y hy, hd,
    trace_shift_mul F E hdeg hres pi hpi β c x hx, cancel_linear]
  have hnd : ¬ 3 ∣ h := fun hd => hp (dvd_mul_of_dvd_right hd 2)
  rw [show y.val = _ from coreRep_val F E hdeg hres pi hpi h hh z, add_sub_cancel_left]
  exact IwahoriGradedTrace.phase F E hdeg hres pi hpi ψ hψ hchar h hh hnd β hβ z.val

include htype hm hβ hc hx in
/-- Normalized finite sum for the even core branch of the automorphic
factor, evaluated on the actual inducing coefficient. -/
theorem normalized_core_sum (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
    (h : ℕ) (hh : 0 < h) (he : m = 2 * h) (hlt : 3 * (ν.conductor - 1) < m) :
    letI := residueFieldFintype F
    let b := embUnit F E hdeg hres pi hpi x
    let y := coreRep F E hdeg hres pi hpi h hh
    (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ ^ 3 *
      (∑ z, (ψ.character (b.val * ((y z).val - 1)).trace : ℂ) *
        coefficient F I χ ν (y z)⁻¹) =
      CubicQuadraticGauss.G (ResidueField F) (basePsi F ψ hψ)
        ((commonResidue F E hdeg hres).symm
          (residueMap E (leadingUnit E pi hpi m β hβ))) := by
  letI := residueFieldFintype F
  letI : CharP (ResidueField F) 3 := by
    have heq : ringChar (ResidueField F) = 3 := hchar
    exact heq ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  dsimp only
  rw [← normalized_plane]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  exact core_summand F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ν c hc x hx
    hchar hp h he hlt z

end
end GL3LLC.AutomorphicCubic
