import GL3LLC.AdaptedIntertwining
import GL3LLC.AutomorphicReduction
import GL3LLC.AutomorphicCoreSum
import GL3LLC.AutomorphicHighSum

/-!
# Character-twisted automorphic epsilon factors

The two branches of thm:general-automorphic-factors follow from the
Godement–Jacquet calculation with the character model. Both hold for
any ordinary linearizer with the stated order. Separability of the
parameter field is unnecessary.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriDeterminantPhase CubicStationaryArithmetic Section17Supercuspidal
open Section17ClassicalDepth CompactInducedLine

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ) (hρ : IsSupercuspidal ρ)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E c)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)

open EpsilonPower
open CubicResidueData CubicTwistResidue AutomorphicScalarSum
open scoped Classical

include hm hβ htype hψ hind hρ hc hx hchar hp in
theorem core_value (hlt : 3 * (ν.conductor - 1) < m) :
    letI := residueFieldFintype F
    let a := (commonResidue F E hdeg hres).symm (residueMap E (leadingUnit E pi hpi m β hβ))
    ∀ s, epsilon F (twist F ρ ν.character) ψ s =
      C F E ψ β ξ ν c x *
        (if Even m then CubicQuadraticGauss.G (ResidueField F) (basePsi F ψ hψ) a else 1) *
        power F (m : ℤ) s := by
  letI := residueFieldFintype F
  have hs : S m (ν.conductor - 1) = m := max_eq_left hlt.le
  dsimp only
  intro s
  rcases Nat.even_or_odd m with he | ho
  · rw [if_pos he]
    obtain ⟨h, he⟩ := he
    have hh : 0 < h := by omega
    have he' : m = 2 * h := by omega
    have hmem := coreRep_mem F E hdeg hres pi hpi h hh
    have hI := (htype.2.2 h hh he').2.choose
    have hv := even_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp
      h (by omega) (by omega) _ hmem (fun z => hI (coreRep_mem_plane F E hdeg hres pi hpi h hh z))
      (coreRep_sep F E hdeg hres pi hpi h hh)
      (coreRep_cover F E hdeg hres pi hpi ψ m β ξ I χ htype hchar h hh he') s
    have hn := normalized_core_sum F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ν c hc x hx
      hchar hp h hh he' hlt
    dsimp only at hn
    rw [hs, hn] at hv
    exact hv
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), mul_one, ← hs]
    exact odd_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp (hs.symm ▸ ho) s

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
  [Module.Finite F E] in
include hψ in
private theorem scalar_algebra (hd : 0 < ν.conductor - 1)
    (u : Fˣ) (hu : (u : F) = c) (Γ : AdmissibleGamma F ν ψ)
    (z : ℂ) (hz : (ν.character u : ℂ)⁻¹ ^ 3 * (ψ.character (u : F) : ℂ) ^ 3 * z =
      deltaFinite ν ψ Γ ^ 3) (s : ℂ) :
    C F E ψ β ξ ν c x * z * power F ((3 * (ν.conductor - 1) : ℕ) : ℤ) s =
      (ξ x : ℂ)⁻¹ * (ψ.character (Algebra.trace F E β) : ℂ) *
        (ν.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  subst c
  rw [LocalWeil.lineEpsilon_cube F ψ hψ ν hd Γ s, ← hz, C, show 3 * (u : F) =
    (u : F) + u + u by ring, ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul,
    ContinuousAddChar.map_add_eq_mul, Units.val_mul, Units.val_mul, Units.val_mul,
    map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  have hnu := Units.ne_zero (ν.character u)
  field_simp

include hψ hc in
private theorem odd_cube (hd : 0 < ν.conductor - 1) (ho : Odd (ν.conductor - 1))
    (u : Fˣ) (hu : (u : F) = c) (Γ : AdmissibleGamma F ν ψ) :
    (ν.character u : ℂ)⁻¹ ^ 3 * (ψ.character (u : F) : ℂ) ^ 3 * 1 = deltaFinite ν ψ Γ ^ 3 := by
  subst c
  have hv := (hc.1.resolve_left (fun h => by omega)).2
  have hval : ord F (u : F) = ((-((ν.conductor : ℤ) + ψ.conductor)) : WithTop ℤ) := by
    rw [hv, hψ]
    norm_cast
    omega
  obtain ⟨r, hr⟩ := ho
  have hlin := hc.2
  rw [show (ν.conductor - 1) / 2 + 1 = r+1 by omega] at hlin
  rw [StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even F ν ψ (r+1) (by omega)
    (by omega) u hval hlin Γ, mul_pow, mul_one]

include hm hβ htype hψ hind hρ hc hx hchar hp

set_option maxHeartbeats 1200000 in
theorem scalar_value (hlt : m < 3 * (ν.conductor - 1)) :
    ∃ u : Fˣ, (u : F) = c ∧ ∀ (Γ : AdmissibleGamma F ν ψ) (s : ℂ),
      epsilon F (twist F ρ ν.character) ψ s =
        (ξ x : ℂ)⁻¹ * (ψ.character (Algebra.trace F E β) : ℂ) *
          (ν.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ * LocalWeil.lineEpsilon F ν ψ Γ s ^ 3 := by
  have hs : S m (ν.conductor - 1) = 3 * (ν.conductor - 1) := max_eq_right hlt.le
  have hd : 0 < ν.conductor - 1 := by omega
  have hv := (hc.1.resolve_left (fun h => by omega)).2
  let u := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hv]; simp))
  refine ⟨u, rfl, ?_⟩
  intro Γ s
  rcases Nat.even_or_odd (ν.conductor - 1) with he | ho
  · obtain ⟨a, ha⟩ := he
    have ha' : 0 < a := by omega
    have he' : ν.conductor - 1 = 2 * a := by omega
    letI := residueFieldFintype F
    let ϖ := integralNorm F E pi
    have hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F) := by
      unfold ϖ
      rw [coe_integralNorm]
      exact CubicNormResidue.norm_uniformizer F E hres _ hpi
    have hI := high_le F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ν hchar a ha' he' hlt
    have hR := R_mem F ϖ hϖ a ha'
    have hh := even_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp
      (3 * (a : ℤ)) (by omega) (by omega) (R F ϖ hϖ a ha') hR (fun i => hI (hR i))
      (fun i j => (R_inv_mul_R_mem_iff F ϖ hϖ a ha' i j).mp)
      (fun g hg _ => (exists_unique_R F ϖ hϖ a ha' g hg).exists) s
    have hz := high_sum F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ν c hc x hx hchar
      a ha' he' hlt u rfl ϖ hϖ Γ
    rw [hh, hs]
    exact scalar_algebra F E ψ hψ β ξ ν c x hd u rfl Γ _ hz s
  · have ho' : Odd (S m (ν.conductor - 1)) := by
      rw [hs]
      exact Odd.mul (by decide : Odd 3) ho
    have hz := odd_cube F ψ hψ ν c hc hd ho u rfl Γ
    rw [odd_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp ho', hs]
    simpa only [mul_one] using scalar_algebra F E ψ hψ β ξ ν c x hd u rfl Γ 1 hz s

/-- Both equalities for every ordinary linearizer, with the resulting
Swan conductor of the actual determinant twist. -/
theorem automorphic_factors :
    swanConductor F (twist F ρ ν.character) = S m (ν.conductor - 1) ∧
    CubicWeil.FormulasAt F E m ψ hψ ξ β
      ((commonResidue F E hdeg hres).symm (residueMap E (leadingUnit E pi hpi m β hβ)))
      ν c x (epsilon F (twist F ρ ν.character) ψ) := by
  have hlow := core_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp
  have hhigh := scalar_value F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp
  refine ⟨?_, hlow, hhigh⟩
  have hne : m ≠ 3 * (ν.conductor - 1) := fun h => hp ⟨_, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u, _, hu⟩ := hhigh hlt
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
    have he := hu Γ
    simp_rw [LocalWeil.lineEpsilon_cube F ψ hψ ν (by omega) Γ, ← mul_assoc] at he
    rw [show S m (ν.conductor - 1) = 3 * (ν.conductor - 1) from max_eq_right hlt.le]
    exact swan_of_formula F _ ψ _ _ he
  · rw [show S m (ν.conductor - 1) = m from max_eq_left hlt.le]
    exact swan_of_formula F _ ψ _ _ (hlow hlt)

omit hc hx hρ in
/-- In particular neither the field element nor its determinant vanishes.
The argument works for inseparable cubic fields as well. -/
theorem all_automorphic_twists :
    swanConductor F (twist F ρ ν.character) = S m (ν.conductor - 1) ∧
    ∃ c : F, TwistCoefficient F ψ ν c ∧ ∃ x : Eˣ,
      (x : E) = β + algebraMap F E c ∧
      (normUnits F E x : F) ≠ 0 ∧
      CubicWeil.FormulasAt F E m ψ hψ ξ β
      ((commonResidue F E hdeg hres).symm (residueMap E (leadingUnit E pi hpi m β hβ)))
      ν c x (epsilon F (twist F ρ ν.character) ψ) := by
  have hρ := adapted_supercuspidal F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ ξ I χ htype ρ hind
  obtain ⟨c, hc⟩ := exists_twistCoefficient F hchar ψ hψ ν
  have ho := shift_order F E hdeg hres m hp β hβ ψ ν c hc
  let x := Units.mk0 (β + algebraMap F E c) ((ord_ne_top_iff E).mp (by rw [ho]; simp))
  have hx : (x : E) = β + algebraMap F E c := rfl
  obtain ⟨hs, hform⟩ := automorphic_factors F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hc x hx hchar hp
  exact ⟨hs, c, hc, x, hx, Units.ne_zero _, hform⟩

omit hc hx in
/-- Conductor of the untwisted representation, without choosing any
auxiliary character or stationary parameter in the statement. -/
theorem model_swan : swanConductor F ρ = m := by
  let ν := trivialQuasiCharData F
  have he : twist F ρ ν.character = ρ := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro v
    rw [twist_apply]
    change (1 : ℂ) • ρ g v = _
    rw [one_smul]
  obtain ⟨c, hc⟩ := exists_twistCoefficient F hchar ψ hψ ν
  have ho := shift_order F E hdeg hres m hp β hβ ψ ν c hc
  let x := Units.mk0 (β + algebraMap F E c) ((ord_ne_top_iff E).mp (by rw [ho]; simp))
  have hs := (automorphic_factors F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ
    ν c hc x rfl hchar hp).1
  rw [he] at hs
  exact hs.trans (max_eq_left (show 3 * (ν.conductor - 1) ≤ m by change 3 * (0 - 1 : ℕ) ≤ m; omega))

end
end GL3LLC.AutomorphicCubic
