import GL3LLC.BoundaryCharacterExtension
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Unit characters of prescribed Swan conductor

Characters trivial on a unit layer are the dual of the corresponding finite
unit quotient. Removing the preceding layer gives the exact positive Swan
count. Prescribing the value on a uniformizer identifies these characters
with continuous quasi-characters of the whole multiplicative group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open LocalCorrectionCharacter BoundaryCharacterExtension Filter Topology

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Triviality of a character of the valuation-zero units on the specified layer. -/
def TrivialOnUnits (r : ℕ) (χ : unitGroup F →* ℂˣ) : Prop :=
  ∀ u : unitGroup F, (u : Fˣ) ∈ unitFiltration F r → χ u = 1

/-- Unit characters of Swan conductor at most `m`, including the trivial character. -/
def BoundedUnitCharacters (m : ℕ) :=
  {χ : unitGroup F →* ℂˣ // TrivialOnUnits F (m+1) χ}

/-- Unit characters of multiplicative conductor exactly `m+1`. -/
def ExactUnitCharacters (m : ℕ) :=
  {χ : unitGroup F →* ℂˣ // TrivialOnUnits F (m+1) χ ∧ ¬ TrivialOnUnits F m χ}

namespace BoundedUnitCharacters

variable (m : ℕ)

/-- Descent to the finite quotient realizes the unit characters as its complex dual. -/
def dualEquiv : BoundedUnitCharacters F m ≃
    (UnitFiltrationQuotient F 0 (m+1) (Nat.zero_le _) →* ℂˣ) where
  toFun χ := QuotientGroup.lift (unitFiltrationInside F (Nat.zero_le (m+1))) χ.val
    fun u hu => χ.property u ((mem_unitFiltrationInside F _ u).mp hu)
  invFun ψ := ⟨ψ.comp (QuotientGroup.mk' (unitFiltrationInside F (Nat.zero_le (m+1)))), by
    intro u hu
    exact (congrArg ψ ((QuotientGroup.eq_one_iff _).mpr
      ((mem_unitFiltrationInside F (Nat.zero_le (m+1)) u).mpr hu))).trans (map_one ψ)⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv _ := QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun _ => rfl)

private def dualSelf (G : Type) [CommGroup G] [Finite G] : (G →* ℂˣ) ≃ G :=
  (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv

private def quotientEquiv : BoundedUnitCharacters F m ≃
    UnitFiltrationQuotient F 0 (m+1) (Nat.zero_le _) :=
  (dualEquiv F m).trans (dualSelf (UnitFiltrationQuotient F 0 (m+1) (Nat.zero_le _)))

instance : Finite (BoundedUnitCharacters F m) :=
  Finite.of_equiv _ (quotientEquiv F m).symm

theorem card :
    Nat.card (BoundedUnitCharacters F m) = (residueCard F - 1) * residueCard F ^ m := by
  exact (Nat.card_congr (quotientEquiv F m)).trans
    (unitFiltrationQuotient_card_zero F (Nat.succ_pos m))

variable (π : Fˣ) (hπ : ord F (π : F) = 1) (z : ℂˣ)

include hπ in
/-- A finite-level unit character extends uniquely after prescribing its value at `π`. -/
theorem extend (η : BoundedUnitCharacters F m) :
    ∃! χ : ContinuousQuasiChar F, (∀ u : unitGroup F, χ u = η.val u) ∧ χ π = z := by
  let p : ringOfIntegers F := ⟨π, (mem_lattice_zero_iff F).mp (by
    rw [mem_lattice,hπ]; simp)⟩
  have hp : (ValuativeRel.valuation F).IsUniformizer (p : F) :=
    (ord_eq_one_iff_isUniformizer F _).mp hπ
  have he : unitGroupUniformizerUnit F p hp = π := Units.ext rfl

  let f := characterFromUnitCharacter F p hp η.val z
  have hu (u : unitGroup F) : f u = η.val u := by
    have ho : unitGroupOrderOfUnit F u = 0 := by
      apply WithTop.coe_eq_coe.mp
      rw [← unitGroupOrderOfUnit_spec]
      exact (mem_unitGroup_iff_ord_eq_zero F u).mp u.property
    unfold f
    rw [characterFromUnitCharacter_apply, unitGroupUnitPart_of_mem_unitGroup F p hp u u.property,
      ho, zpow_zero, mul_one]
  have ht (u : Fˣ) (hu' : u ∈ unitFiltration F (m+1)) : f u = 1 := by
    let v : unitGroup F := ⟨u, unitFiltration_le_unitGroup F _ hu'⟩
    exact (hu v).trans (η.property v hu')
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_one f
    change Tendsto f (𝓝 1) (𝓝 (f 1))
    rw [map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(unitFiltration_isOpen F (m+1)).mem_nhds (one_mem _)] with u hu'
    exact (ht u hu').symm
  let χ : ContinuousQuasiChar F := ⟨f,hcont⟩
  have hv : χ π = z := by
    have ho : unitGroupOrderOfUnit F π = 1 := by
      apply WithTop.coe_eq_coe.mp
      rw [← unitGroupOrderOfUnit_spec]
      exact hπ
    have hpart : unitGroupUnitPart F p hp π = 1 := by
      apply Subtype.ext
      simp [unitGroupUnitPart, he, ho]
    change characterFromUnitCharacter F p hp η.val z π = z
    rw [characterFromUnitCharacter_apply, hpart, ho, map_one, zpow_one, one_mul]
  refine ⟨χ,⟨hu,hv⟩,fun ψ hψ => ?_⟩
  have h := characterFromUnitCharacter_unique F p hp η.val z (chi := ψ.toMonoidHom)
    hψ.1 (he.symm ▸ hψ.2)
  exact ContinuousMonoidHom.ext fun x => DFunLike.congr_fun h x

end BoundedUnitCharacters

namespace ExactUnitCharacters

variable (m : ℕ)

instance : Finite (ExactUnitCharacters F m) :=
  Finite.of_injective (β := BoundedUnitCharacters F m) (fun χ => (⟨χ.val,χ.property.1⟩ : BoundedUnitCharacters F m))
    fun _ _ he => Subtype.ext (congrArg (fun ψ : BoundedUnitCharacters F m => ψ.val) he)

/-- A bounded unit character either comes from the preceding quotient
or is nontrivial on the last layer. -/
def split (hm : 0 < m) :
    BoundedUnitCharacters F m ≃
      BoundedUnitCharacters F (m-1) ⊕ ExactUnitCharacters F m := by
  classical
  let p : BoundedUnitCharacters F m → Prop := fun χ => TrivialOnUnits F m χ.val
  have h : ∀ {χ : unitGroup F →* ℂˣ}, TrivialOnUnits F m χ →
      TrivialOnUnits F (m+1) χ :=
    fun hχ u hu => hχ u (unitFiltration_antitone F (Nat.le_succ _) hu)
  refine (Equiv.sumCompl p).symm.trans (Equiv.sumCongr ?_ ?_)
  · unfold BoundedUnitCharacters
    rw [Nat.sub_add_cancel hm]
    exact Equiv.subtypeSubtypeEquivSubtype h
  · exact Equiv.subtypeSubtypeEquivSubtypeInter _ (fun χ => ¬ TrivialOnUnits F m χ)

theorem card (hm : 0 < m) :
    Nat.card (ExactUnitCharacters F m) = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  have h := Nat.card_congr (split F m hm)
  rw [Nat.card_sum, BoundedUnitCharacters.card, BoundedUnitCharacters.card] at h
  apply Nat.add_left_cancel (n := (residueCard F - 1) * residueCard F ^ (m-1))
  rw [← h, show residueCard F ^ m = residueCard F ^ (m-1) * residueCard F by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  generalize residueCard F ^ (m-1) = t
  have hq := one_lt_residueCard F
  generalize residueCard F = q at *
  cases q with
  | zero => omega
  | succ q => simp only [Nat.succ_sub_one]; ring

/-- Restriction of a continuous character to the units at its exact positive conductor. -/
def restrict (χ : ContinuousQuasiChar F) (h : IsMultiplicativeConductor F χ (m+1)) :
    ExactUnitCharacters F m :=
  ⟨χ.toMonoidHom.comp (unitGroup F).subtype, fun u hu => h.trivial u hu, by
    intro ht
    apply h.not_trivialOnPredecessor
    intro u hu
    exact ht ⟨u,unitFiltration_le_unitGroup F m hu⟩ hu⟩

@[simp] theorem restrict_apply (χ : ContinuousQuasiChar F)
    (h : IsMultiplicativeConductor F χ (m+1)) (u : unitGroup F) :
    (restrict F m χ h).val u = χ u := rfl

variable (π : Fˣ) (hπ : ord F (π : F) = 1) (z : ℂˣ)

include hπ in
private theorem restrict_bijective :
    Function.Bijective (fun χ : {χ : ContinuousQuasiChar F //
      IsMultiplicativeConductor F χ (m+1) ∧ χ π = z} =>
        restrict F m χ.val χ.property.1) := by
  constructor
  · intro χ ψ hc
    let η : BoundedUnitCharacters F m :=
      ⟨(restrict F m χ.val χ.property.1).val, fun u hu => χ.property.1.trivial u hu⟩
    apply Subtype.ext
    refine (BoundedUnitCharacters.extend F m π hπ z η).unique
      ⟨fun _ => rfl,χ.property.2⟩ ⟨?_,ψ.property.2⟩
    exact fun u => congrArg (fun η : ExactUnitCharacters F m => η.val u) hc.symm
  · intro η
    obtain ⟨χ,⟨hu,hv⟩,_⟩ := BoundedUnitCharacters.extend F m π hπ z ⟨η.val,η.property.1⟩
    have hχ : IsMultiplicativeConductor F χ (m+1) := by
      apply IsMultiplicativeConductor.of_succ_boundary
      · intro x hx
        let v : unitGroup F := ⟨x,unitFiltration_le_unitGroup F _ hx⟩
        exact (hu v).trans (η.property.1 v hx)
      · intro h
        exact η.property.2 (fun u hu' => (hu u).symm.trans (h u hu'))
    exact ⟨⟨χ,hχ,hv⟩, Subtype.ext (MonoidHom.ext hu)⟩

/-- The value on a uniformizer can be prescribed independently of the unit character. -/
def restrictEquiv :
    {χ : ContinuousQuasiChar F // IsMultiplicativeConductor F χ (m+1) ∧ χ π = z} ≃
      ExactUnitCharacters F m :=
  Equiv.ofBijective _ (restrict_bijective F m π hπ z)

@[simp] theorem restrictEquiv_apply
    (χ : {χ : ContinuousQuasiChar F // IsMultiplicativeConductor F χ (m+1) ∧ χ π = z})
    (u : unitGroup F) :
    (restrictEquiv F m π hπ z χ).val u = χ.val u := rfl

include hπ in
theorem card_normalized (hm : 0 < m) :
    Nat.card {χ : ContinuousQuasiChar F // IsMultiplicativeConductor F χ (m+1) ∧ χ π = z} =
      (residueCard F - 1)^2 * residueCard F ^ (m-1) :=
  (Nat.card_congr (restrictEquiv F m π hπ z)).trans (card F m hm)

/-- For a totally ramified extension, restriction to the units identifies
exactly the characters differing by an unramified twist from the base. -/
theorem restrict_eq_iff_norm_twist (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [IsModuleTopology F E] (hres : residueDegree F E = 1)
    (χ ψ : ContinuousQuasiChar E) (hχ : IsMultiplicativeConductor E χ (m+1))
    (hψ : IsMultiplicativeConductor E ψ (m+1)) :
    restrict E m χ hχ = restrict E m ψ hψ ↔
      ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧ ψ = χ * ν.compNorm := by
  have hn (u : unitGroup E) : normUnits F E u ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, ord_norm, hres, one_nsmul]
    exact (mem_unitGroup_iff_ord_eq_zero E u).mp u.property
  constructor
  · intro h
    obtain ⟨t,ht⟩ := exists_ord_eq E 1
    have ht0 := (ord_ne_top_iff E).mp (show ord E t ≠ ⊤ by simp [ht])
    let ϖ := Units.mk0 t ht0
    have hv : ord E (ϖ : E) = 1 := ht
    have hw : ord F (normUnits F E ϖ : F) = 1 := by
      rw [coe_normUnits, ord_norm, hres, one_nsmul, hv]
    obtain ⟨ν,⟨hu,hν⟩,_⟩ := BoundedUnitCharacters.extend F 0 (normUnits F E ϖ) hw
      (ψ ϖ / χ ϖ) ⟨1,fun _ _ => rfl⟩
    have hu' (u : Fˣ) (h' : u ∈ unitGroup F) : ν u = 1 := hu ⟨u,h'⟩
    refine ⟨ν,hu',?_⟩
    let η : BoundedUnitCharacters E m :=
      ⟨(restrict E m χ hχ).val,fun u hu => hχ.trivial u hu⟩
    apply (BoundedUnitCharacters.extend E m ϖ hv (ψ ϖ) η).unique
    · exact ⟨fun u => congrArg (fun ξ : ExactUnitCharacters E m => ξ.val u) h.symm, rfl⟩
    · constructor
      · intro u
        change χ u * ν (normUnits F E u) = χ u
        rw [hu' _ (hn u), mul_one]
      · change χ ϖ * ν (normUnits F E ϖ) = ψ ϖ
        rw [hν, mul_div_cancel]
  · rintro ⟨ν,hu,rfl⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    change χ u = χ u * ν (normUnits F E u)
    rw [hu _ (hn u),mul_one]

end ExactUnitCharacters

namespace ExactUnitCharacters

variable (π : Fˣ) (hπ : ord F (π : F) = 1) (m : ℕ)

/-- Restrict the normalized characters, with conductor expressed numerically,
to the finite quotient of the units. -/
def normalizedOneEquiv :
    {χ : ContinuousQuasiChar F // χ π = 1 ∧
      (canonicalLocalQuasiCharData F χ).conductor = m+1} ≃ ExactUnitCharacters F m := by
  refine (Equiv.subtypeEquivRight ?_).trans (restrictEquiv F m π hπ 1)
  intro χ
  have hc := (canonicalLocalQuasiCharData F χ).isConductor
  constructor
  · rintro ⟨hχ,he⟩
    exact ⟨he ▸ hc,hχ⟩
  · rintro ⟨hχ,he⟩
    exact ⟨he,hc.unique hχ⟩

include hπ in
theorem finite_normalized_one :
    Finite {χ : ContinuousQuasiChar F // χ π = 1 ∧
      (canonicalLocalQuasiCharData F χ).conductor = m+1} :=
  Finite.of_equiv _ (normalizedOneEquiv F π hπ m).symm

include hπ in
theorem card_normalized_one (hm : 0 < m) :
    Nat.card {χ : ContinuousQuasiChar F // χ π = 1 ∧
      (canonicalLocalQuasiCharData F χ).conductor = m+1} =
      (residueCard F - 1)^2 * residueCard F ^ (m-1) :=
  (Nat.card_congr (normalizedOneEquiv F π hπ m)).trans (card F m hm)

end ExactUnitCharacters

end
end GL3LLC
