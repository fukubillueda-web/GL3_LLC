import GL3LLC.RelativeLaurentUnit
import GL3LLC.RelativeTransfer

/-!
# Restriction from the torus to the punctured disk

The Laurent coordinate is the invertible parameter of the disk.
Specializing the resulting map gives the original germ at zero, so
the determinant character pulls back with its continuity and vertical values.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier.RelativeBasis

open AffineEtale LocalWeil Geometry

noncomputable section

variable {k K : Type} [Field k] [Field K] {ι : ℂ ≃+* PadicAlgCl 2}

/-- The torus coordinate goes to the parameter of the punctured disk,
and polynomials in the family coordinate are constant series. -/
def torusMap (k : Type) [Field k] : Torus k →+* Punctured k[X] :=
  LaurentPolynomial.eval₂ ((algebraMap k[X]⟦X⟧ (Punctured k[X])).comp PowerSeries.C)
    (diskParameter k[X])

theorem specialize_torusMap (y : k[X] →+* K) :
    (specialize y).comp (torusMap k) = puncture y .zero := by
  apply RingHom.ext
  intro r
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T j c =>
    rw [map_mul, map_mul, RingHom.comp_apply, RingHom.comp_apply, torusMap, puncture,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
      RingHom.comp_apply, RingHom.comp_apply, specialize_apply,
      PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    exact congrArg (fun u : K⸨X⸩ˣ => HahnSeries.C (y c) * (u : K⸨X⸩))
      ((map_zpow (Units.map (specialize y).toMonoidHom) (diskParameter k[X]) j).trans
        (by rw [specialize_diskParameter]))

private def torusLoop (k : Type) [Field k] :
    Loop (genericPoint (Punctured k[X])) →* Loop (genericPoint (Torus k)) :=
  letI := (torusMap k).toAlgebra
  let p := (path_exists (genericPoint (Torus k)) ((genericPoint (Punctured k[X])).over (Torus k))).some
  (Loop.transport p).toMonoidHom.comp (Loop.restrict (Torus k) _)

def pullTorus (L : DetLine ι k) : Loop (genericPoint (Punctured k[X])) →* ℂˣ :=
  L.χ.comp (torusLoop k)

theorem continuous_pullTorus (L : DetLine ι k) :
    Continuous (fun g => ι (pullTorus L g : ℂ)) := by
  suffices h : Continuous (torusLoop k) from L.continuous.comp h
  letI := (torusMap k).toAlgebra
  let z := genericPoint (Punctured k[X])
  let p := (path_exists (genericPoint (Torus k)) (z.over (Torus k))).some
  exact (Loop.continuous_transport p).comp (Loop.continuous_restrict _ z)

theorem pullTorus_rational (L : DetLine ι k) :
    ∃ M : IntermediateField ℚ_[2] (PadicAlgCl 2),
      FiniteDimensional ℚ_[2] M ∧ ∀ g, ι (pullTorus L g : ℂ) ∈ M := by
  obtain ⟨M,hM,h⟩ := L.rational
  exact ⟨M,hM,fun g => h (torusLoop k g)⟩

private def torusGerm [Finite K] (u : Torus k →+* K⸨X⸩) (g : W K⸨X⸩) :=
  Loop.transport (path_exists (genericPoint (Torus k)) (geometricPoint u)).some
    (galoisLoop u g.val)

theorem pullTorus_germ [Finite K] (L : DetLine ι k) (y : k[X] →+* K) (g : W K⸨X⸩) :
    pullTorus L (germ y g) = L.χ (atGerm .zero y g) := by
  change _ = L.χ (torusGerm (puncture y .zero) g)
  rw [← specialize_torusMap]
  letI := (torusMap k).toAlgebra
  let z := genericPoint (Punctured k[X])
  let p := (path_exists (genericPoint (Torus k)) (z.over (Torus k))).some
  let q := (path_exists z (geometricPoint (specialize y))).some
  change L.χ (Loop.transport p (Loop.restrict (Torus k) z
    (Loop.transport q (galoisLoop (specialize y) g.val)))) = _
  rw [Loop.restrict_transport, restrict_galois, Loop.transport_trans]
  exact Loop.transport_independent L.χ _ _ _

section Constants

private theorem const_X_unit :
    IsUnit (((algebraMap k[X]⟦X⟧ (Punctured k[X])).comp
      (PowerSeries.map (Polynomial.C : k →+* k[X]))) PowerSeries.X) := by
  rw [RingHom.comp_apply, PowerSeries.map_X]
  exact (diskParameter k[X]).isUnit

/-- Embed a Laurent series as a family independent of the affine parameter. -/
def constantLaurent (k : Type) [Field k] : k⸨X⸩ →+* Punctured k[X] :=
  IsLocalization.Away.lift PowerSeries.X const_X_unit

theorem specialize_constantLaurent (y : k[X] →+* K) :
    (specialize y).comp (constantLaurent k) = WittLift.map (y.comp Polynomial.C) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : k⟦X⟧))
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, RingHom.comp_apply, constantLaurent,
    IsLocalization.Away.lift_eq, RingHom.comp_apply, specialize_apply, RingHom.comp_apply,
    LaurentSeries.coe_algebraMap, ← RingHom.comp_apply (PowerSeries.map y),
    ← PowerSeries.map_comp]
  ext i
  rw [WittLift.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split <;> simp

def constantLaurentUnit (u : k⸨X⸩ˣ) : (Punctured k[X])ˣ :=
  Units.map (constantLaurent k).toMonoidHom u

theorem specialize_constantLaurentUnit (y : k[X] →+* K) (u : k⸨X⸩ˣ) :
    Units.map (specialize y).toMonoidHom (constantLaurentUnit u) =
      Units.map (WittLift.map (y.comp Polynomial.C)).toMonoidHom u :=
  Units.ext (DFunLike.congr_fun (specialize_constantLaurent y) (u : k⸨X⸩))

theorem constantLaurentUnit_baseChange (y : k[X] →+* K) (u : k⸨X⸩ˣ) :
    Units.map (specialize y).toMonoidHom (constantLaurentUnit u) =
      Units.map (algebraMap k⸨X⸩
        (LaurentConstants.Extension (y.comp Polynomial.C))).toMonoidHom u :=
  specialize_constantLaurentUnit y u

end Constants

end
end GL3LLC.Fourier.RelativeBasis
