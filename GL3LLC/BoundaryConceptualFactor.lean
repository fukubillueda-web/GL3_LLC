import GL3LLC.DeepNormalForm
import GL3LLC.AutomorphicCubicFactors
import GL3LLC.CubicScalarTwist
import GL3LLC.CubicWildDifferent
import GL3LLC.CubicSourceGaussian

/-!
# The common central factor of the automorphic twists

For every quadratic linearizer the same shifted element controls both
the trace phase and the leading Gaussian. In the scalar range the cube
of the rank-one factor supplies the trace contribution of the scalar.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWeil

/-- The coefficient on the one-third layer linearizes on the half layer as well. -/
theorem exists_linearizer (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (ν : LocalQuasiCharData F) :
    ∃ c : F, Linearizes F ψ ν c := by
  let d := ν.conductor-1
  obtain ⟨c, hc, hν⟩ := CubicTwistLinearizer.exists_coefficient F hchar ψ hψ ν d rfl
  refine ⟨c, hc, hν, ?_⟩
  change ∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
    ν.character u = ψ.character (c * ((u : F) - 1))
  rcases hc with ⟨hd, rfl⟩ | ⟨hd, hord⟩
  · simpa only [hd, Nat.zero_div, zero_mul] using hν
  · have h₂ : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hchar]; norm_num)
    have ho : ord F c = ((-((ν.conductor : ℤ) + ψ.conductor)) : WithTop ℤ) := by
      rw [hord, hψ]
      norm_cast
      omega
    exact StationaryQuadraticConductor.quadratic_linearization_restrict
      F ν.character ψ.character ψ.conductor ψ.isConductor ν.conductor
      (d / 3 + 1) (d / 2 + 1) (by omega) (by omega) (by omega) c ho h₂ hν

end GL3LLC.CubicWeil

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriDeterminantPhase
open CubicResidueData CubicTwistResidue CubicStationaryArithmetic
open Section17ClassicalDepth EpsilonPower

variable {F M : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup M] [Module ℂ M] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (ρ : Representation ℂ (Group3 F) M) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (ν : LocalQuasiCharData F)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

omit [CharP (ResidueField F) 3] in
include hp in
/-- The order condition of a prescribed linearizer gives the shifted unit. -/
theorem exists_shift_of_linearizes (c : F) (hlin : CubicWeil.Linearizes F ψ ν c) :
    ∃ x : A.Eˣ, (x:A.E) = A.β + algebraMap F A.E c ∧
      ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ) := by
  have ho := shift_order F A.E A.degree A.res m hp A.β A.order ψ ν c
    (of_linearizes F ψ ν c hlin)
  exact ⟨Units.mk0 _ ((ord_ne_top_iff A.E).mp (by rw [ho]; simp)), rfl, ho⟩

include hψ hp

/-- A single shift works at the quadratic and ordinary linearization depths. -/
theorem exists_linearized_shift :
    ∃ (c : F) (x : A.Eˣ), CubicWeil.Linearizes F ψ ν c ∧
      (x:A.E) = A.β + algebraMap F A.E c ∧
      ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ) := by
  obtain ⟨c, hc⟩ := CubicWeil.exists_linearizer F p₃ ψ hψ ν
  obtain ⟨x, hx, ho⟩ := A.exists_shift_of_linearizes ψ hp ν c hc
  exact ⟨c, x, hc, hx, ho⟩

variable [CharZero F] (c : F) (hc : CubicWeil.Linearizes F ψ ν c)
  (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E c)
  (ho : ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ))

include hmodel hc hx

set_option maxHeartbeats 1200000 in
/-- Both stationary ranges in terms of the shifted element and its leading residue. -/
theorem conceptual_factor_at :
    swanConductor F (twist F ρ ν.character) = S m (ν.conductor-1) ∧
    ∀ s : ℂ, epsilon F (twist F ρ ν.character) ψ s =
      (ξ x : ℂ)⁻¹ * (ν.character (normUnits F A.E x) : ℂ)⁻¹ *
      (ψ.character (Algebra.trace F A.E (x:A.E)) : ℂ) *
      CubicSourceGaussian.factor F A.E A.degree A.res A.pi A.uniformizer ψ hψ
        (S m (ν.conductor-1)) x ho * power F (S m (ν.conductor-1):ℤ) s := by
  letI := residueFieldFintype F
  obtain ⟨_,I,χ,htype,hind⟩ := hmodel
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm hp
    ψ hψ p₃ A.β A.order ξ I χ htype ρ hind
  obtain ⟨hsw,hcore,hscalar⟩ := automorphic_factors F A.E A.degree A.res A.pi A.uniformizer
    ψ hψ m hm A.β A.order ξ I χ htype ρ hind hρ ν c (of_linearizes F ψ ν c hc) x hx p₃ hp
  refine ⟨hsw, ?_⟩
  intro s
  let d := ν.conductor-1
  let a := leadingUnit A.E A.pi A.uniformizer (S m d) (x:A.E) ho
  have ha : (a:A.E) = (A.β + algebraMap F A.E c) * (A.pi:A.E)^S m d :=
    congrArg (fun y : A.E => y * (A.pi:A.E)^S m d) hx
  have htr : Algebra.trace F A.E (x:A.E) = Algebra.trace F A.E A.β + 3*c := by
    rw [hx, map_add, Algebra.trace_algebraMap, A.degree, nsmul_eq_mul, Nat.cast_three]
  rw [htr, CubicSourceGaussian.factor]
  have hne : 3*d ≠ m := fun h => hp ⟨d, h.symm⟩
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · have hr : S m d = m := max_eq_left hlo.le
    have hlead := leading_residue_core F A.E (ramification_three F A.E A.degree A.res)
      m d hlo A.pi A.uniformizer A.β A.order c hc.1 a ha
    rw [hlead, hr, hcore hlo s]
  · obtain ⟨u,hu,hval⟩ := hscalar hhi
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
    have hd : 0 < d := by omega
    have hc' := (hc.1.resolve_left (fun h => by omega)).2
    obtain ⟨w,_,hw⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res p₃ A.pi A.uniformizer
    have hlead := leading_residue_scalar F A.E A.degree A.res p₃ m d w hhi
      A.pi A.uniformizer hw A.β A.order c hc' a ha
    have hπ : (ValuativeRel.valuation F).IsUniformizer (integralNorm F A.E A.pi : F) := by
      rw [coe_integralNorm]
      exact CubicNormResidue.norm_uniformizer F A.E A.res _ A.uniformizer
    have hr : S m d = 3*d := max_eq_right hhi.le
    subst c
    have hcube := CubicScalarTwist.scalar_identity F p₃ ψ hψ ν d hd (by omega)
      u hc' hc.2.1 (integralNorm F A.E A.pi) hπ (Algebra.trace F A.E A.β)
      (normUnits F A.E x) Γ
    rw [hlead, hr, hval Γ s, LocalWeil.lineEpsilon_cube F ψ hψ ν hd Γ s, ← mul_assoc]
    exact congrArg (fun z : ℂ => z * power F (↑(3*d:ℕ)) s) (by
      simpa only [← mul_assoc] using congrArg (fun z : ℂ => (ξ x : ℂ)⁻¹ * z) hcube.symm)

/-- The conceptual matrix factor at the central point for every twist. -/
theorem conceptual_factor :
    epsilon F (twist F ρ ν.character) ψ (1/2) =
      (ξ x : ℂ)⁻¹ * (ν.character (normUnits F A.E x) : ℂ)⁻¹ *
      (ψ.character (Algebra.trace F A.E (x:A.E)) : ℂ) *
      CubicSourceGaussian.factor F A.E A.degree A.res A.pi A.uniformizer ψ hψ
        (S m (ν.conductor-1)) x ho := by
  rw [(A.conceptual_factor_at ψ hψ hp ρ ξ hmodel ν c hc x hx ho).2, power_half, mul_one]

end GL3LLC.CubicParameter
