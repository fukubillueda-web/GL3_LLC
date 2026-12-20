import GL3LLC.BoundaryInduction

/-!
# Constructing the initial boundary character from a quartic root

The old linear phase and the new corrected phase give the same value
on the parameter cube after removing its norm. This is the compatibility
needed to prescribe a character on all of the new multiplicative group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData CubicTwistResidue AutomorphicCubic ResidualCharThree
open ArtinTraceCharacter GodementJacquet Section17IwahoriPowers

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A D : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s₀ : F) (hA : A.Depressed N s₀)
  (hs₀ : s₀ = 0 ∨ ord F s₀ = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)
  (y : ResidueField F)
  (hy : y^4 - residueMap F v₀ * y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0)
  (had : A.IsAdapted ψ) (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)
local notation "r₁" => (y^2 / residueMap F (leadingUnit F ϖ hϖ m N hN))
local notation "Ψ" => (absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0)
local notation "s₁" => (liftSecond h ϖ y)

include hψ₀ hm hp hA hs₀ hv₀ hy had hξ in
theorem initial_cube :
    ξ A.paramUnit ^ 3 = ξ (A.scalarUnits A.normUnit) * Ψ (-r₁) := by
  have hm' : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hv := exists_boundary_ratio h hm N s₀ hN ϖ hϖ v₀ hv₀
  have hlin (u : A.Eˣ) (hu : u ∈ unitFiltration A.E h) :
      ξ u = ψ.character (Algebra.trace F A.E (A.β * ((u:A.E)-1))) := by
    have h := A.adapted_linear ψ hm' had ξ hξ u (unitFiltration_antitone A.E (by omega) hu)
    rwa [traceAddCharData_apply] at h
  letI := residueFieldFintype F
  rw [← BoundaryQuarticResidues.phase (norm_digit_ne_zero ϖ hϖ N hN) hy]
  exact A.boundary_cube_character h hm hp N s₀ hA hN hs₀ A.paramUnit rfl A.normUnit
    (A.depressed_norm_eq hp N s₀ hA) ψ hψ₀ _ hv ξ hlin

include hψ hm hp hA hξ in
theorem initial_lift (g : Group3 F) (hAD : A.SameAt D g)
    (hD : D.Depressed N s₁) (hs : ord F s₁ = ((-(h:ℤ)):WithTop ℤ))
    (hd : D.HasDifferent h) (a : ResidueField F) (k : ContinuousQuasiChar D.E)
    (hk : D.IsCorrection ψ hψ h a k) (hl : D.LinearProduct ψ h k)
    (hcube : ξ A.paramUnit ^ 3 = ξ (A.scalarUnits A.normUnit) * Ψ (-r₁))
    (hnorm : NormalizedPsi F ψ) :
    ∃! χ : ContinuousQuasiChar D.E, A.BoundaryValues D k ξ (ξ A.paramUnit) χ := by
  have hn : (A.normUnit:F) = N := A.depressed_norm_eq hp N s₀ hA
  have hr := exists_liftSecond_ratio h hm N s₁ hN ϖ hϖ y rfl
  obtain ⟨hu, hv⟩ := D.boundary_cube_phase h hm hp N s₁ hD hN (.inr hs)
    D.paramUnit rfl A.normUnit hn ψ hnorm _ hr
  apply A.boundary_lift D ψ hψ h hm hp g hAD hd a k hk ξ hξ hl A.normUnit
    (ξ A.paramUnit) hu
  rw [hl _ hu, hv]
  exact hcube

omit [CharP (ResidueField F) 3] in
include hψ hm hp he hlt hA hs₀ had hξ in
theorem boundary_original_conductor (hchar : residueCharacteristic F = 3) :
    QuasiCharTrivialOnUnitFiltration A.E ξ (h+1) ∧
    (s₀ = 0 → QuasiCharTrivialOnUnitFiltration A.E ξ h) ∧
    (s₀ ≠ 0 → IsMultiplicativeConductor A.E ξ (h+1)) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hd := A.depressed_different hp hchar e he N s₀ hA (by omega)
  rcases hs₀ with heq | ho
  · obtain ⟨w, hw, hw'⟩ := hd.1 heq
    have ht := (A.depressed_conductor ψ hψ hpos had w hw ξ hξ).1 (by omega)
    rw [show (m+1)/2 = h by omega] at ht
    exact ⟨fun u hu => ht u (unitFiltration_antitone A.E (by omega) hu),
      fun _ => ht, fun hn => (hn heq).elim⟩
  · have ht := (A.depressed_conductor ψ hψ hpos had h (hd.2 h hm ho) ξ hξ).2 hm
    have hn : s₀ ≠ 0 := (ord_ne_top_iff F).mp (by rw [ho]; exact WithTop.coe_ne_top)
    exact ⟨ht.trivial, fun heq => (hn heq).elim, fun _ => ht⟩

include hψ hψ₀ hm hp he hlt hA hs₀ hv₀ hy had hξ in
set_option maxHeartbeats 1900000 in
/-- The initial character is unique with the prescribed values. This
also gives the cube identity, the half-depth trace phase, and the
discriminant-corrected Weil representation with its twist conductors. -/
theorem boundary_initial_character :
    ξ A.paramUnit ^ 3 = ξ (A.scalarUnits A.normUnit) * Ψ (-r₁) ∧
    ∃ (D : CubicParameter F m) (g : Group3 F) (a : ResidueField F)
        (k χ : ContinuousQuasiChar D.E) (hd : D.HasDifferent h),
      A.SameAt D g ∧ D.IsSimple ψ ∧ D.Depressed N s₁ ∧
      InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧
      a ≠ 0 ∧ D.Normalized a ∧ r₁ = a * D.derivativeDigit h hd ^ 2 ∧
      D.IsCorrection ψ hψ h a k ∧ IsMultiplicativeConductor D.E k (h+1) ∧
      (∀ t ∈ unitFiltration F 1, k (D.scalarUnits t) = 1) ∧
      D.LinearProduct ψ h k ∧ D.Corrected ψ k h ∧ A.BoundaryValues D k ξ (ξ A.paramUnit) χ ∧
      (∀ χ', A.BoundaryValues D k ξ (ξ A.paramUnit) χ' → χ' = χ) ∧
      A.BoundaryInduction D ψ h ξ χ := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have hcube := A.initial_cube ψ hψ₀ h hm hp N s₀ hA hs₀ hN ϖ hϖ v₀ hv₀ y hy had ξ hξ
  have hy' := BoundaryQuarticResidues.root_ne_zero (norm_digit_ne_zero ϖ hϖ N hN) hy
  have hs : ord F s₁ = ((-(h:ℤ)):WithTop ℤ) :=
    StationaryActualBetaOrder.teichmuller_uniformizer_zpow_order F h ϖ hϖ y hy'
  obtain ⟨D,g,a,hAD,hsD,hd,ha,hn,hD,hc,hmix,_⟩ :=
    A.boundary_parameter ψ hψ p₃ h hm hp e he hlt N s₀ s₁ hA hs₀ hs had.1
  obtain ⟨k,hk⟩ := D.exists_corrector_weak ψ hψ hψ₀ hp h hd (by omega) (by omega) a ha
  have hact := D.boundary_quartic_action h hm hp a ha hn N s₁ hD hN ϖ hϖ y p₃ hh hd hs
    rfl (residueMap F v₀) hy
  have hl := A.boundary_linear D ψ hψ hψ₀ h hm hp g hAD had hc N s₀ s₁ hD hmix ϖ hϖ
    v₀ hv₀ y rfl hd a ha hn k hk hact
  obtain ⟨χ,hχ,hu⟩ := A.initial_lift D ψ hψ h hm hp N s₀ hA hN ϖ hϖ y ξ hξ g hAD hD
    hs hd a k hk hl hcube hψ₀
  obtain ⟨_,_,hr,hr'⟩ := D.boundary_ratio_derivative h hm hp a ha hn N s₁ hD hN ϖ hϖ
    y p₃ hh hd hs rfl
  have hk' := D.correction_conductor ψ hψ hψ₀ hp h hd (by omega) a ha k hk
  rw [show 3*h-m=h by omega] at hk'
  exact ⟨hcube, D,g,a,k,χ,hd,hAD,hsD,hD,hc,ha,hn,hr.symm.trans hr',hk,hk',
    D.correction_base_principal ψ hψ h hd (by omega) a k hk,hl,
    (D.boundary_corrected_iff ψ hψ h hm hp k).mpr hl,hχ,hu,
    A.boundary_values_weil D ψ hψ p₃ h hm hp hd k ξ _ χ hl hχ⟩

end GL3LLC.CubicParameter
