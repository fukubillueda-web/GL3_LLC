import GL3LLC.FourierRegularShift

/-!
# Automorphic factors throughout the Fourier deformation

The shift is one Laurent unit over the parameter line. The additive
phase comes from one polynomial and both Gaussian inputs are constants.
The bound on the multiplicative character holds at every point, including
where the parameter substitution is inseparable.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open WittPolar LaurentEmbedding.Extension GodementJacquet CompactInducedLine
open Section17ClassicalDepth ResidualCharThree CubicResidueData

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- The shifted unit, its phase and the two leading coefficients work
simultaneously for every finite specialization and every adapted model. -/
theorem automorphic_family (a : WittPolar.Vector k n) (m e l : ℕ) (c : kˣ)
    (ha : Standard a) (hm : m = weight a) (hpos : 3 < m) (hp : ¬ 3 ∣ m)
    (he : e ≤ n) (hml : m - 1 = 3^e * l) (hl : 0 < l)
    (Γ : ContinuousQuasiChar k⸨X⸩) (hr : Represents a Γ) (ν : ContinuousQuasiChar k⸨X⸩) :
    ∃ (X : k[X]⸨X⸩ˣ) (R : k[X]) (A B : k),
      A ≠ 0 ∧ (m < 3*sw ν → B ≠ 0) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 3] (y : k[X] →+* K),
        let g := y.comp Polynomial.C
        let T := WittLift.map y (deformedT a m e l c)
        let ξ := deformedXi a m e l ha hm hpos hp y (familyTame a Γ y)
        let ν' := baseChange g ν
        ∃ (hT : 0 < T.order) (h3 : T.order = 3),
          let Θ := ξ * normLine T hT ν'
          sw Θ ≤ max (m-1) (3*sw ν) ∧
          ∀ (I : Subgroup (Group3 K⸨X⸩)) (χ : I →* ℂˣ),
            CubicAdapted T hT h3 m (WittLift.map y (deformedBeta a m e l)) ξ I χ →
            let P := GodementJacquet.twist K⸨X⸩ (rep I χ) ν'
            swanConductor K⸨X⸩ P = max m (3*sw ν) ∧
              (GodementJacquet.central K⸨X⸩ P (laurentPsi K) : ℂ) =
                (Θ (specializeUnit y X) : ℂ)⁻¹ *
                (absoluteTraceAddCharThreeUnits K standardPsi0 (y R) : ℂ) *
                residualGauss m (sw ν) (g A) (g B) := by
  obtain ⟨C, hC, hCy⟩ := exists_family_linearizer ν
  obtain ⟨X, _, R, _, _, hX⟩ := regular_shift a m e l c ha hm hpos hp ν C hC
  obtain ⟨_, _, _, _, _, hlead⟩ := deformed_orders a m e l c ha hm hpos hp
  refine ⟨X, R, (critical a m).coeff (-(m : ℤ)), C.coeff (-(sw ν : ℤ)), ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := exists_critical_leading a m ha hm hpos hp
    rw [hb]
    exact neg_ne_zero.mpr b.ne_zero
  · intro h
    have hd : 0 < sw ν := by omega
    have ho : ord k⸨X⸩ C = ↑(-(sw ν : ℤ)) :=
      (hC.1.resolve_left (fun e => hd.ne' e.1)).2
    have hn : C ≠ 0 := (ord_ne_top_iff _).mp (by rw [ho]; exact WithTop.coe_ne_top)
    rw [ord_laurent hn, WithTop.coe_eq_coe] at ho
    rw [← ho]
    exact mt HahnSeries.coeff_order_eq_zero.mp hn
  intro K _ _ _ y g T ξ ν'
  obtain ⟨hT, h3, _, _, _, hβ, _, _, _, hξ, _⟩ :=
    deformed_type a m e l c ha hm hpos hp he hml hl y (familyTame a Γ y)
      (familyTame_trivial a Γ hr y)
  have hsw : sw ν' = sw ν := baseChange_sw g ν
  refine ⟨hT, h3, ?_, ?_⟩
  · have hb := mul_norm_sw_le T hT h3 ξ ν' m hξ
    rwa [hsw] at hb
  intro I χ ht
  obtain ⟨hx, hR⟩ := hX K y hT
  have hv := automorphic_value T hT h3 m (by omega) hp (WittLift.map y (deformedBeta a m e l))
    hβ ξ I χ ht ν' (WittLift.map g C) (hCy K g) (specializeUnit y X) hx
  dsimp only at hv
  rw [hsw, WittLift.map_coeff, hlead, WittLift.map_coeff] at hv
  rw [hR]
  exact hv

end GL3LLC.Fourier
