import GL3LLC.BoundaryTracePair
import GL3LLC.BoundaryTopAction
import GL3LLC.BoundaryCubePhase

/-!
# The boundary inducing character on principal units

A root of the quartic makes the leading correction equal the error
between the two linear trace phases. This proves the identity at the
middle layer and starts the descent.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers AutomorphicCubic
open CubicResidueData CubicTwistResidue ResidualCharThree ArtinTraceCharacter

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (g : Group3 F) (hAD : A.SameAt D g) (had : A.IsAdapted ψ)
  (hc : InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix))
  (N s₀ s₁ : F) (heq : D.Depressed N s₁)
  (hmix : (A.matrix * D.embedAt g D.β).trace = -(s₀+s₁))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)
  (y : ResidueField F) (hs₁ : s₁ = liftSecond h ϖ y)
  (hdiff : D.HasDifferent h) (a : ResidueField F) (ha : a ≠ 0) (hn : D.Normalized a)
  (k : ContinuousQuasiChar D.E) (hk : D.IsCorrection ψ hψ h a k)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

def LinearProduct : Prop :=
  ∀ u : D.Eˣ, u ∈ unitFiltration D.E h → ∀ hu : u ∈ unitFiltration D.E 1,
    D.principalProduct k ⟨u,hu⟩ =
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1)))

include hψ₀ hm hp hAD had hc heq hmix hϖ hv₀ hs₁ ha hn hk in
set_option maxHeartbeats 1200000 in
theorem boundary_linear (hact :
    a / (a * D.derivativeDigit h hdiff ^ 3 * D.normPiDigit h ϖ hϖ) = residueMap F v₀ - y) :
    D.LinearProduct ψ h k := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  intro u hu hu'
  apply A.boundary_product_of_error D ψ h hh hm g hAD had k u hu hu'
  obtain ⟨z,v,hv,hval,huv⟩ := D.boundary_top_representative h hm hp ϖ hϖ u hu
  have hk' := D.correction_conductor ψ hψ hψ₀ hp h hdiff (by omega) a ha k hk
  rw [show 3*h-m = h by omega] at hk'
  have hvk := D.boundary_top_action ψ hψ hψ₀ h hm hp hdiff a ha hn k hk ϖ hϖ
    (residueMap F v₀) y hact z v hval
  have he := A.boundary_error_digit D ψ h hp g hψ₀ N s₀ s₁ heq hmix ϖ hϖ v₀ hv₀ y hs₁ z
  have hku := hk'.trivial _ huv
  rw [map_div, div_eq_one] at hku
  rw [hku, hvk, A.boundary_error_congr D ψ hψ h g hAD hc u v hv huv, hval, add_sub_cancel_left]
  exact he.symm

omit [CharP (ResidueField F) 3] in
include hψ hm hdiff in
theorem LinearProduct.trivial (hl : D.LinearProduct ψ h k) :
    ∀ u : unitFiltration D.E 1, u.val ∈ unitFiltration D.E (h+1) →
      D.principalProduct k u = 1 := by
  intro u hu
  rw [hl u.val (unitFiltration_antitone D.E (by omega) hu) u.property]
  let ψD := traceAddCharData F D.E ψ
  have hcond : ψD.conductor = (h:ℤ)-1 := CubicTraceImage.traceAddCharData_conductor
    F D.E D.degree D.res h D.pi D.uniformizer hdiff ψ hψ
  have hx := (mem_unitFiltration_succ_iff_sub_mem_lattice D.E h u.val).mp hu
  have hb : D.β ∈ lattice D.E (-(m:ℤ)) := (mem_lattice D.E).mpr D.order.ge
  exact (ψD.trivialOnLattice_iff _).mpr (by omega) _ (mul_mem_lattice D.E hb hx)

omit [CharZero F] in
include hψ hm hp in
theorem boundary_corrected_iff : D.Corrected ψ k h ↔ D.LinearProduct ψ h k := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have hchar := D.residue_three p₃
  have hq (u : D.Eˣ) (hu : u ∈ unitFiltration D.E h) :
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1-((u:D.E)-1)^2/2))) =
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E)-1))) := by
    have hx := StationaryQuadraticConductor.unit_displacement_mem D.E hh hu
    have h2 : ord D.E (2:D.E) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic D.E (by norm_num)
        (by rw [show residueCharacteristic D.E = 3 from ringChar.eq _ 3]; norm_num)
    have hz : ψ.character (-(Algebra.trace F D.E (D.β * (((u:D.E) - 1)^2 / 2)))) = 1 := by
      apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
      apply neg_mem_lattice F
      apply CubicWildDifferent.trace_integral F D.E D.degree D.res p₃ D.pi D.uniformizer
      have hb : D.β ∈ lattice D.E (-(m:ℤ)) := (mem_lattice D.E).mpr D.order.ge
      rw [← mul_div_assoc, div_mem_lattice_iff D.E 2 _ 0 0 h2, pow_two]
      exact lattice_antitone D.E (by omega)
        (mul_mem_lattice D.E hb (mul_mem_lattice D.E hx hx))
    rw [mul_sub D.β ((u:D.E)-1), map_sub, sub_eq_add_neg _ (Algebra.trace _ _ _),
      ContinuousAddChar.map_add_eq_mul, hz, mul_one]
  exact ⟨fun hl u hu hu' => (hl u hu hu').trans (hq u hu),
    fun hl u hu hu' => (hl u hu hu').trans (hq u hu).symm⟩

noncomputable def paramUnit : A.Eˣ :=
  Units.mk0 A.β ((ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top))

noncomputable def normUnit : Fˣ :=
  Units.mk0 A.N ((ord_ne_top_iff F).mp (by rw [A.norm_order]; exact WithTop.coe_ne_top))

noncomputable abbrev scalarUnits := Units.map (algebraMap F A.E).toMonoidHom

variable (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)

/-- Restriction on principal units, central restriction, and value on
a generator of the valuation quotient. -/
def BoundaryValues (z : ℂˣ) (χ : ContinuousQuasiChar D.E) : Prop :=
  (∀ u : unitFiltration D.E 1, χ u.val = D.principalProduct k u) ∧
  (∀ t : Fˣ, χ (D.scalarUnits t) = ξ (A.scalarUnits t)) ∧ χ D.paramUnit = z

include hm hp hAD hdiff hk hξ in
theorem boundary_lift (hl : D.LinearProduct ψ h k)
    (n : Fˣ) (z : ℂˣ) (hu : D.paramUnit ^ 3 / D.scalarUnits n ∈ unitFiltration D.E h)
    (hz : z ^ 3 = ξ (A.scalarUnits n) * D.principalProduct k
      ⟨D.paramUnit ^ 3 / D.scalarUnits n, unitFiltration_antitone D.E
        (Nat.pos_of_ne_zero fun he => hp (by simp [hm,he])) hu⟩) :
    ∃! χ : ContinuousQuasiChar D.E, A.BoundaryValues D k ξ z χ := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun he => hp (by simp [hm,he])
  exact A.lift_principalProduct D g hAD ξ hξ k
    (D.correction_base_principal ψ hψ h hdiff (by omega) a k hk) hp D.paramUnit D.order
    h (LinearProduct.trivial D ψ hψ h hm hdiff k hl) n (unitFiltration_antitone D.E hh hu) z hz

end GL3LLC.CubicParameter
