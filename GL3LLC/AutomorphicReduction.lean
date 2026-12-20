import GL3LLC.AutomorphicCharacterModel

/-!
# The constant factor and the odd and even reductions

We separate the value at the translated field element from the unit
sum. This also identifies the exact scalar additive character at 3c.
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

/-- The common coefficient of eq:general-GJ-central-value. -/
def C : ℂ :=
  (ξ x : ℂ)⁻¹ * (ν.character (normUnits F E x) : ℂ)⁻¹ *
    (ψ.character (Algebra.trace F E β + 3 * c) : ℂ)

include htype hx in
theorem center_eq :
    let b := embUnit F E hdeg hres pi hpi x
    (ψ.character b.val.trace : ℂ) * coefficient F I χ ν b⁻¹ = C F E ψ β ξ ν c x := by
  obtain ⟨hb, ht⟩ := htype.1 x
  dsimp only
  rw [coefficient_inv F I χ ν _ hb, ht, det_embUnit, trace_shift F E hdeg hres pi hpi β c x hx,
    C, mul_comm]

include htype hx in
theorem summand_eq (y : Group3 F) (hy : y ∈ I) :
    let b := embUnit F E hdeg hres pi hpi x
    summand F ψ b (coefficient F I χ ν) y = C F E ψ β ξ ν c x *
      ((ψ.character (b.val * (y.val - 1)).trace : ℂ) * coefficient F I χ ν y⁻¹) := by
  let b := embUnit F E hdeg hres pi hpi x
  have hb : b ∈ I := (htype.1 x).choose
  have htr : (b*y).val.trace = b.val.trace + (b.val * (y.val-1)).trace := by
    rw [mul_sub, mul_one, Matrix.trace_sub, add_sub_cancel, Units.val_mul]
  change summand F ψ b _ _ = _
  rw [summand, htr, ContinuousAddChar.map_add_eq_mul, Units.val_mul, mul_inv_rev,
    coefficient_mul F I χ ν _ _ (I.inv_mem hy) (I.inv_mem hb),
    ← center_eq F E hdeg hres pi hpi ψ m β ξ I χ htype ν c x hx]
  dsimp only [b]
  ring

include hm hβ htype hψ hind hρ hc hx hchar hp

theorem odd_value (ho : Odd (S m (ν.conductor - 1))) :
    ∀ s, epsilon F (twist F ρ ν.character) ψ s =
      C F E ψ β ξ ν c x * power F (S m (ν.conductor - 1) : ℤ) s := by
  let r := S m (ν.conductor - 1)
  let N : ℤ := ((r / 2 + 1 : ℕ) : ℤ)
  have hn : 0 < N := by unfold N; omega
  have hord : ord E (x : E) = ((-(r : ℤ)) : WithTop ℤ) := by
    rw [hx]
    exact shift_order F E hdeg hres m hp β hβ ψ ν c hc
  obtain ⟨hb, hi, hd⟩ := embUnit_depth F E hdeg hres pi hpi r x hord
  obtain ⟨hf, hcoeff⟩ := twisted_phase F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ
    hind ν c hc x hx hchar N hn rfl
  intro s
  have he := odd_formula F E hdeg hres pi hpi _ (supercuspidal_twist F ρ hρ ν) ψ hψ
    r ho N rfl hn _ hb hi hd _ hf hcoeff s
  rw [center_eq F E hdeg hres pi hpi ψ m β ξ I χ htype ν c x hx] at he
  exact he

set_option maxHeartbeats 1000000 in
theorem even_value {ι : Type} [Fintype ι] (r : ℤ) (hr : 0 < r)
    (he : (S m (ν.conductor - 1) : ℤ) = 2*r)
    (y : ι → Group3 F) (hy : ∀ i, y i ∈ U F r hr) (hI : ∀ i, y i ∈ I)
    (hsep : ∀ i j, (y i)⁻¹ * y j ∈ U F (r+1) (by omega) → i = j)
    (hcover : ∀ g ∈ U F r hr, g ∈ I → ∃ i, (y i)⁻¹ * g ∈ U F (r+1) (by omega)) :
    let b := embUnit F E hdeg hres pi hpi x
    ∀ s, epsilon F (twist F ρ ν.character) ψ s =
      C F E ψ β ξ ν c x *
        (((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹)^3 *
          (∑ z, (ψ.character (b.val * ((y z).val-1)).trace : ℂ) *
            coefficient F I χ ν (y z)⁻¹)) * power F (S m (ν.conductor - 1) : ℤ) s := by
  let q := S m (ν.conductor - 1)
  have he' : Even q := ⟨r.toNat, by unfold q; omega⟩
  have hn : 0 < r + 1 := by omega
  have hn' : r + 1 = ((q / 2 + 1 : ℕ) : ℤ) := by unfold q; omega
  have hord : ord E (x : E) = ((-(q : ℤ)) : WithTop ℤ) := by
    rw [hx]
    exact shift_order F E hdeg hres m hp β hβ ψ ν c hc
  obtain ⟨hb, hi, hd⟩ := embUnit_depth F E hdeg hres pi hpi q x hord
  obtain ⟨hf, hcoeff⟩ := twisted_phase F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ
    hind ν c hc x hx hchar (r+1) hn hn'
  let b := embUnit F E hdeg hres pi hpi x
  have hbI : b ∈ I := (htype.1 x).choose
  have hcov (g) (hg : g ∈ U F r hr) (h : coefficient F I χ ν (b*g)⁻¹ ≠ 0) :
      ∃ i, (y i)⁻¹ * g ∈ U F (r+1) hn := by
    apply hcover g hg
    have hbg := I.inv_mem ((coefficient_ne_zero_iff F I χ ν _).mp h)
    simpa using I.mul_mem (I.inv_mem hbI) hbg
  dsimp only
  intro s
  have h := finite_formula F E hdeg hres pi hpi _ (supercuspidal_twist F ρ hρ ν) ψ hψ
    q (r+1) r hn' (by unfold q; omega) hr hn b hb hi hd _ hf hcoeff y hy hsep hcov s
  rw [normalizer, if_pos he'] at h
  rw [h]
  have hs := fun i => summand_eq F E hdeg hres pi hpi ψ m β ξ I χ htype ν c x hx (y i) (hI i)
  dsimp only at hs
  unfold b
  simp_rw [hs]
  rw [← Finset.mul_sum]
  ring

end
end GL3LLC.AutomorphicCubic
