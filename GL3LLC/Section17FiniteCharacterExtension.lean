import GL3LLC.Section17WeilLoweringCompletion2
import GL3LLC.BoundaryCharacterExtension
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace GL3LLC.Section17FiniteCharacterExtension

open LanglandsFirstMainLemma
open Filter Topology
open GL3LLC.LocalCorrectionCharacter

noncomputable section

/-! Extension of a character from one unit-filtration layer.  The only
algebraic input is the standard injectivity of the divisible group of complex
units; continuity is then forced by triviality on a positive unit layer. -/

private noncomputable def complexUnitsRootable : RootableBy ℂˣ ℤ :=
  rootableByOfPowLeftSurj (A := ℂˣ) (α := ℤ) (fun {n} hn => by
    intro z
    cases n with
    | ofNat n =>
        have hn0 : n ≠ 0 := by
          intro hn0
          apply hn
          simp [hn0]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) hnpos
        have hw0 : w ≠ 0 := by
          intro hwz
          rw [hwz, zero_pow (by omega)] at hw
          exact Units.ne_zero z hw.symm
        refine ⟨Units.mk0 w hw0, ?_⟩
        apply Units.ext
        change ((Units.mk0 w hw0 : ℂˣ) ^ (n : ℤ) : ℂ) = (z : ℂ)
        simpa [hw]
    | negSucc n =>
        obtain ⟨w, hw⟩ :=
          IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.succ_pos n)
        have hw0 : w ≠ 0 := by
          intro hwz
          rw [hwz, zero_pow (Nat.succ_ne_zero n)] at hw
          exact Units.ne_zero z hw.symm
        refine ⟨(Units.mk0 w hw0)⁻¹, ?_⟩
        apply Units.ext
        simp [zpow_negSucc, hw])

private noncomputable def complexUnitsDivisible : DivisibleBy (Additive ℂˣ) ℤ := by
  letI : RootableBy ℂˣ ℤ := complexUnitsRootable
  exact divisibleByOfSMulRightSurj (A := Additive ℂˣ) (α := ℤ) (fun {n} hn => by
    change Function.Surjective (fun a : ℂˣ => a ^ n)
    exact RootableBy.surjective_pow (A := ℂˣ) (α := ℤ) hn)

private noncomputable def layerInclusion
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ) :
    unitFiltration F d →* unitFiltration F 0 :=
  Subgroup.inclusion (unitFiltration_antitone F (Nat.zero_le d))

private theorem layerInclusion_injective
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ) :
    Function.Injective (layerInclusion (F := F) d) := by
  intro u v huv
  apply Subtype.ext
  exact congrArg (fun x : unitFiltration F 0 => (x : Fˣ)) huv

private noncomputable def extendLayerHomData
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ)
    (ψ : UnitGradedPiece F d →* ℂˣ) :
    ∃ g : Additive (unitFiltration F 0) →+ Additive ℂˣ,
      g.comp (MonoidHom.toAdditive (layerInclusion (F := F) d)) =
        MonoidHom.toAdditive (ψ.comp (unitGradedMk F d)) := by
  let f : unitFiltration F d →* ℂˣ :=
    ψ.comp (unitGradedMk F d)
  letI : DivisibleBy (Additive ℂˣ) ℤ := complexUnitsDivisible
  obtain ⟨g, hg⟩ :=
    (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
      (MonoidHom.toAdditive (layerInclusion (F := F) d))
      (by
        intro u v huv
        change Additive.toMul u = Additive.toMul v
        change layerInclusion d (Additive.toMul u) =
          layerInclusion d (Additive.toMul v) at huv
        exact layerInclusion_injective (F := F) d huv)
      (MonoidHom.toAdditive f)
  exact ⟨g, hg⟩

private noncomputable def extendLayerHom
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ)
    (ψ : UnitGradedPiece F d →* ℂˣ) :
    unitFiltration F 0 →* ℂˣ :=
  MonoidHom.toAdditive.symm (Classical.choose (extendLayerHomData d ψ))

private theorem extendLayerHom_on_layer
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ)
    (ψ : UnitGradedPiece F d →* ℂˣ) (u : unitFiltration F d) :
    extendLayerHom d ψ ((layerInclusion d) u) = ψ (unitGradedMk F d u) := by
  let f : unitFiltration F d →* ℂˣ := ψ.comp (unitGradedMk F d)
  have hcomp := congrArg
    (fun h : Additive (unitFiltration F d) →+ Additive ℂˣ =>
      h (Additive.ofMul u))
    (Classical.choose_spec (extendLayerHomData d ψ))
  let g := Classical.choose (extendLayerHomData d ψ)
  change g (Additive.ofMul ((layerInclusion d) u)) =
      Additive.ofMul (f u) at hcomp
  have hcomp' : g (Additive.ofMul ((layerInclusion d) u)) =
      Additive.ofMul (f u) := by
    exact hcomp
  change Additive.toMul
      ((MonoidHom.toAdditive (MonoidHom.toAdditive.symm g))
        (Additive.ofMul ((layerInclusion d) u))) = f u
  rw [MonoidHom.toAdditive.apply_symm_apply]
  simpa using congrArg (fun x : Additive ℂˣ => Additive.toMul x) hcomp'

private theorem exists_uniformizer
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ pi : ringOfIntegers F,
      (ValuativeRel.valuation F).IsUniformizer (pi : F) := by
  obtain ⟨pi, hpi⟩ := exists_ord_eq F 1
  have hpi0 : pi ≠ 0 := (ord_ne_top_iff F).1 (by simp [hpi])
  have hpiint : pi ∈ ringOfIntegers F :=
    (mem_lattice_zero_iff F).1 (by rw [mem_lattice, hpi]; simp)
  let pi0 : ringOfIntegers F := ⟨pi, hpiint⟩
  have hpiu : (ValuativeRel.valuation F).IsUniformizer (pi0 : F) :=
    (ord_eq_one_iff_isUniformizer F pi).1 hpi
  exact ⟨pi0, hpiu⟩

private theorem continuous_of_trivial_on_unitFiltration
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ) (chi : Fˣ →* ℂˣ)
    (htriv : ∀ u : Fˣ, u ∈ unitFiltration F (d + 1) → chi u = 1) :
    Continuous chi := by
  apply continuous_of_continuousAt_one chi
  change Tendsto chi (𝓝 (1 : Fˣ)) (𝓝 (chi 1))
  have ht : Tendsto chi (𝓝 (1 : Fˣ)) (𝓝 (1 : ℂˣ)) := by
    rw [tendsto_def]
    intro s hs
    have hs1 : (1 : ℂˣ) ∈ s := mem_of_mem_nhds hs
    apply (unitFiltration_hasBasis_nhds_one F).mem_iff.mpr
    refine ⟨d, trivial, ?_⟩
    intro u hu
    change chi u ∈ s
    rw [htriv u hu]
    exact hs1
  simpa only [map_one] using ht

/-- A nontrivial graded character extends to a continuous character of the
whole multiplicative group with the asserted exact conductor.  The extension
across the valuation is the proved unit/uniformizer decomposition; extension
from the layer to the compact unit group uses Baer's theorem for complex
units, whose divisibility is proved here from algebraic closedness. -/
theorem exists_continuous_extension_of_nontrivial_layer
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℕ)
    (ψ : UnitGradedPiece F d →* ℂˣ) (hψ : ψ ≠ 1) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (d + 1) ∧
        ∀ u : unitFiltration F d,
          χ u = ψ (unitGradedMk F d u) := by
  obtain ⟨pi, hpi⟩ := exists_uniformizer F
  let lambdaChar : unitGroup F →* ℂˣ := extendLayerHom d ψ
  let chi0 : Fˣ →* ℂˣ :=
    BoundaryCharacterExtension.characterFromUnitCharacter F pi hpi lambdaChar 1
  have hchi_layer : ∀ u : unitFiltration F d,
      chi0 u = ψ (unitGradedMk F d u) := by
    intro u
    dsimp [chi0]
    rw [unitGroupUnitPart_of_mem_unitGroup F pi hpi (u : Fˣ)
      (unitFiltration_le_unitGroup F d u.property)]
    simp only [one_zpow, mul_one]
    have hinc :
        (⟨(u : Fˣ), unitFiltration_le_unitGroup F d u.property⟩ : unitGroup F) =
          layerInclusion d u := by
      apply Subtype.ext
      rfl
    rw [hinc]
    exact extendLayerHom_on_layer d ψ u
  have htriv : ∀ u : Fˣ, u ∈ unitFiltration F (d + 1) → chi0 u = 1 := by
    intro u hu
    have hud : u ∈ unitFiltration F d :=
      unitFiltration_antitone F (Nat.le_succ d) hu
    let v : unitFiltration F d := ⟨u, hud⟩
    rw [hchi_layer v]
    have hmk : unitGradedMk F d v = 1 :=
      (unitGradedMk_eq_one_iff F d v).2 hu
    rw [hmk]
    exact ψ.map_one
  let χ : ContinuousQuasiChar F :=
    ⟨chi0, continuous_of_trivial_on_unitFiltration d chi0 htriv⟩
  have hnontriv : ∃ u : unitFiltration F d, χ u ≠ 1 := by
    obtain ⟨q, hq⟩ : ∃ q, ψ q ≠ 1 := by
      by_contra h
      apply hψ
      ext q
      have hq : ψ q = 1 := by
        by_contra hq
        exact h ⟨q, hq⟩
      simpa using hq
    obtain ⟨u, hu⟩ := unitGradedMk_surjective F d q
    refine ⟨u, ?_⟩
    rw [show χ u = chi0 u by rfl, hchi_layer u, hu]
    exact hq
  refine ⟨χ, ?_, ?_⟩
  · refine ⟨htriv, ?_⟩
    intro r hr
    by_contra hnot
    have hrd : r ≤ d := by omega
    obtain ⟨u, hu⟩ := hnontriv
    have hur : (u : Fˣ) ∈ unitFiltration F r :=
      unitFiltration_antitone F hrd u.property
    exact hu (hr (u : Fˣ) hur)
  · exact hchi_layer

theorem canonicalLeadingCharacterExtensionInput
    {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] :
    LeadingCharacterExtensionInput T :=
  { extend := fun d ψ hψ =>
      exists_continuous_extension_of_nontrivial_layer d ψ hψ }

theorem tame_descent_extend_from_leading_layer_proved
    {F T H : Type*} [Field F] [Field T]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Fintype H] [CommGroup H]
    (η : ContinuousQuasiChar T) {d dT : Nat}
    (hpow : ∃ k : Nat, Fintype.card H = 2 ^ k)
    (act : H → ContinuousMonoidHom Tˣ Tˣ)
    (hηinv : ∀ h (u : unitFiltration T dT), η (act h u) = η u)
    (inc : ContinuousMonoidHom Fˣ Tˣ)
    (norm : ContinuousMonoidHom Tˣ Fˣ)
    (hinclude : ∀ u, inc (norm u) = ∏ h : H, act h u)
    (hdepth : ∀ u : unitFiltration F d,
      inc u ∈ unitFiltration T dT)
    (hdepth_succ : ∀ u : unitFiltration F (d + 1),
      inc u ∈ unitFiltration T (dT + 1))
    (hnorm : ∀ u : unitFiltration T dT,
      norm u ∈ unitFiltration F d)
    (hηtriv : QuasiCharTrivialOnUnitFiltration T η (dT + 1))
    (hηnontriv : ∃ u : unitFiltration T dT, η u ≠ 1)
    (hηcube : ∀ u : unitFiltration T dT, η u ^ 3 = 1) :
    ∃ a : Nat, a * Fintype.card H % 3 = 1 ∧
      ∃ χ : ContinuousQuasiChar F,
        IsMultiplicativeConductor F χ (d + 1) ∧
        (∀ u : unitFiltration T dT, χ (norm u) = η u) := by
  exact tame_descent_extend_from_leading_layer
    (canonicalLeadingCharacterExtensionInput (T := F)) η hpow act hηinv inc norm
      hinclude hdepth hdepth_succ hnorm hηtriv hηnontriv hηcube

end

end GL3LLC.Section17FiniteCharacterExtension
