import GL3LLC.FourierGenericMatch
import GL3LLC.FourierNormBound
import GL3LLC.FourierGaussResidue

/-!
# The twisted automorphic scalar on a Laurent fiber

The linearizer is kept fixed throughout. Cubing the rank-one
stationary sum removes the value at the base-field coefficient in
the high-twist formula. Both branches then have the same norm,
character and residue expression, including at inseparable points.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open AutomorphicCubic GodementJacquet IwahoriDeterminantPhase
open CubicWeil CubicResidueData CubicTwistResidue EpsilonPower
open StationaryGaussianFactor Section17ClassicalDepth Section17Supercuspidal
open LaurentEmbedding LaurentEmbedding.Extension CompactInducedLine
open scoped Classical

noncomputable section

section Formulas

variable (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [Algebra F E]


/-- The two Gaussian cases use the leading coefficient of beta or
of the twist linearizer. The latter is needed only for a wild twist. -/
theorem central_formula (hchar : residueCharacteristic F = 3)
    (m : ℕ) (hp : ¬ 3 ∣ m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ξ : ContinuousQuasiChar E) (β : E) (a : ResidueField F)
    (ν : LocalQuasiCharData F) (c : F) (hc : Linearizes F ψ ν c)
    (x : Eˣ) (factor : ℂ → ℂ) (hf : FormulasAt F E m ψ hψ ξ β a ν c x factor)
    (ρ : ringOfIntegers F) (hρ : (ValuativeRel.valuation F).IsUniformizer (ρ : F))
    (b : ResidueField F)
    (hb : ∀ ho : ord F c = ((-((ν.conductor-1 : ℕ) : ℤ)) : WithTop ℤ),
      residueMap F (leadingUnit F ρ hρ (ν.conductor-1) c ho) = b) :
    letI := residueFieldFintype F
    let d := ν.conductor - 1
    let r := max m (3*d)
    factor (1/2) =
      (ξ x : ℂ)⁻¹ * (ν.character (normUnits F E x) : ℂ)⁻¹ *
        (ψ.character (Algebra.trace F E β + 3*c) : ℂ) *
        (if Even r then CubicQuadraticGauss.G (ResidueField F)
          (basePsi F ψ hψ) (if 3*d < m then a else b) else 1) := by
  letI := residueFieldFintype F
  let d := ν.conductor - 1
  have hn : m ≠ 3*d := fun e => hp ⟨d,e⟩
  dsimp only
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨u,hu,he⟩ := hf.2 h
    subst c
    have hd : 0 < d := by omega
    have ho := (hc.1.resolve_left (fun k => (Nat.ne_of_gt hd) k.1)).2
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
    have he' := CubicScalarTwist.deltaFinite_wild F hchar ψ hψ ν d hd
      (by unfold d at hd ⊢; omega) u ho hc.2.1 ρ hρ Γ
    have hg := CubicScalarTwist.stationaryGaussian_cube F hchar ψ hψ d u ho ρ hρ
    rw [hb] at hg
    rw [max_eq_right h.le, if_neg (not_lt_of_ge h.le), ← hg, he Γ, LocalWeil.lineEpsilon_half,
      he', show 3 * (u : F) = (u : F) + u + u by ring,
      ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul,
      ContinuousAddChar.map_add_eq_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    have hnu := Units.ne_zero (ν.character u)
    field_simp
  · rw [max_eq_left h.le, if_pos h, hf.1 h, power_half, mul_one]

end Formulas

open CloseFields WittPolar ResidualCharThree

section Laurent

variable {k : Type} [Field k] [Finite k] [CharP k 3]
  (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m) (B : k⸨X⸩)
  (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m B ξ I χ)
  (ν : ContinuousQuasiChar k⸨X⸩) (c : k⸨X⸩)
  (hc : Linearizes k⸨X⸩ (laurentPsi k) (canonicalLocalQuasiCharData _ ν) c)

local notation "E" => Extension T hT
local notation "deg" => cubic_degree T hT h3
local notation "res" => residue T hT
local notation "π" => uniformizer T hT
local notation "hπ" => uniformizer_isUniformizer T hT
local notation "ψ" => laurentPsi k
local notation "hψ" => laurentPsi_conductor k

include h3 hp hB hc in
theorem shifted_unit :
    ∃ X : k⸨X⸩ˣ, (X : k⸨X⸩) = B + embed T hT c ∧
      ord k⸨X⸩ (X : k⸨X⸩) = ↑(-((max m (3*sw ν) : ℕ) : ℤ)) := by
  have he : ord k⸨X⸩ (B + embed T hT c) = ↑(-((max m (3*sw ν) : ℕ) : ℤ)) :=
    shift_order k⸨X⸩ E deg res m hp (identify T hT B) hB ψ _
      c (of_linearizes _ _ _ _ hc)
  exact ⟨Units.mk0 _ ((ord_ne_top_iff _).mp (by rw [he]; exact WithTop.coe_ne_top)),rfl,he⟩

/-- Residue of the logarithmic differential X dt/t. -/
def phaseResidue (T X : k⸨X⸩) : k :=
  LaurentSupport.residue (X * LaurentSeries.derivative k T / T)

include h3 in
theorem shifted_residue (X : k⸨X⸩) (hx : X = B + embed T hT c) :
    (ψ).character (Algebra.trace k⸨X⸩ E (identify T hT B) + 3*c) =
      absoluteTraceAddCharThreeUnits k standardPsi0 (phaseResidue T X) := by
  have hh := log_trace_residue T hT h3 X
  rw [show identify T hT X = identify T hT B + algebraMap k⸨X⸩ E c by
      rw [hx, map_add, Extension.algebraMap_apply], map_add, Algebra.trace_algebraMap, deg,
      show (3 : ℕ) • c = 3 * c by simp [nsmul_eq_mul]] at hh
  rw [laurentPsi_units,hh]
  rfl

/-- In characteristic three the cube of the high-twist Gaussian
with coefficient b/2 is the Gaussian with coefficient b. -/
def residualGauss (m d : ℕ) (a b : k) : ℂ :=
  letI := Fintype.ofFinite k
  if Even (max m (3*d)) then
    CubicQuadraticGauss.G k (absoluteTraceAddCharThree k standardPsi0)
      (if 3*d < m then a else b)
  else 1

include ht hm hp hB hc in
/-- The automorphic expression in the large conductor specialization
theorem holds on every fiber, with no separability or deepness assumption. -/
theorem automorphic_value (X : k⸨X⸩ˣ) (hx : (X : k⸨X⸩) = B + embed T hT c) :
    let P := twist k⸨X⸩ (rep I χ) ν
    let Θ := ξ * normLine T hT ν
    let R := phaseResidue T (X : k⸨X⸩)
    swanConductor k⸨X⸩ P = max m (3*sw ν) ∧
      (central k⸨X⸩ P ψ : ℂ) =
        (Θ X : ℂ)⁻¹ * (absoluteTraceAddCharThreeUnits k standardPsi0 R : ℂ) *
        residualGauss m (sw ν) (B.coeff (-(m : ℤ))) (c.coeff (-(sw ν : ℤ))) := by
  let x : Eˣ := X
  let y : ContinuousQuasiChar E := ξ
  have hy : (x : E) = identify T hT B + algebraMap k⸨X⸩ E c := hx
  have hi : IsInduced I χ (rep I χ) := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  have hchar : residueCharacteristic k⸨X⸩ = 3 := ringChar.eq _ 3
  have hs := adapted_supercuspidal k⸨X⸩ E deg res π hπ m hm hp ψ hψ hchar
    (identify T hT B) hB y I χ ht _ hi
  let μ := canonicalLocalQuasiCharData k⸨X⸩ ν
  obtain ⟨hw, hf⟩ := automorphic_factors k⸨X⸩ E deg res π hπ ψ hψ m hm (identify T hT B)
    hB y I χ ht _ hi hs μ c (of_linearizes _ _ _ _ hc) x hy hchar hp
  refine ⟨hw,?_⟩
  letI := residueFieldFintype k⸨X⸩
  letI := Fintype.ofFinite k
  have he := central_formula k⸨X⸩ E hchar m hp ψ hψ y (identify T hT B) _ μ c hc x _ hf
    (laurentUniformizer k) (laurentUniformizer_isUniformizer k)
    (laurentResidue k (c.coeff (-(sw ν : ℤ)))) (high_leading_residue k (sw ν) c)
  dsimp only at he
  rw [epsilon, power_half, mul_one, shifted_residue T hT h3 B c _ hx,
    low_leading_residue T hT h3 m B hB, ← apply_ite (laurentResidue k), laurent_G] at he
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, mul_inv]
  exact he

end Laurent

end
end GL3LLC.Fourier
