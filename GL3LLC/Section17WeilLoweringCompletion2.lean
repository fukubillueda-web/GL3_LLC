import GL3LLC.Section17WeilTotalityAssembly
import LanglandsFirstMainLemma.Basic.CharacterConductorExistence
import LanglandsFirstMainLemma.Ramification.NormAboveBreak
import LanglandsFirstMainLemma.Ramification.NormFiltration

/-!
# Weil conductor lowering: the quotient-character completion

This is the corrected Section 17 worker file.  In particular, it never chooses a
set-theoretic lift of a quotient and calls it a character.  Multiplicativity is
obtained either from a `MulEquiv` or from an explicitly supplied character
extension theorem.

The local representation-theoretic inputs are records at the bottom of the
file.  They are deliberately not hidden in a theorem asserting the final Weil
lowering statement.
-/

namespace GL3LLC

open LanglandsFirstMainLemma

/-! ## The actual top graded norm isomorphism -/

noncomputable def norm_graded_iso_at_mxi
    {T M : Type*} [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M]
    [Module.Free T M] [Module.Finite T M]
    [PrimeCyclicExtension T M]
    {b dT mxi : Nat}
    (ht : PrimeCyclicExtension.IsLowerBreak T M b)
    (hres : residueDegree T M = 1)
    (pi : ringOfIntegers M)
    (hpi : (ValuativeRel.valuation M).IsUniformizer (pi : M))
    (hgen : Algebra.adjoin (ringOfIntegers T) ({pi} : Set (ringOfIntegers M)) = ⊤)
    (hdegree : Module.finrank T M = 3)
    (hmxi : mxi = 3 * dT - 2 * b)
    (hgt : b < mxi) :
    UnitGradedPiece M mxi ≃* UnitGradedPiece T dT := by
  have hbd : b < dT := by omega
  have hdepth : aboveBreakSourceDepth b (Module.finrank T M) dT = mxi := by
    rw [hdegree, aboveBreakSourceDepth_eq b 3 (by omega)]
    omega
  rw [← hdepth]
  exact normGradedAboveBreakEquiv T M ht hbd hres pi hpi hgen

theorem tame_norm_unitFiltration_surjective_break_succ_exact
    {F K : Type*} [Field F] [Field K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra F K] [ValuativeExtension F K]
    [Module.Free F K] [Module.Finite F K]
    [PrimeCyclicExtension F K]
    (ht : PrimeCyclicExtension.IsLowerBreak F K 0)
    (hres : residueDegree F K = 1)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K))
    (hgen : Algebra.adjoin (ringOfIntegers F) ({pi} : Set (ringOfIntegers K)) = ⊤) :
    ∀ u : Fˣ, u ∈ unitFiltration F 1 →
      ∃ x : Kˣ, x ∈ unitFiltration K 1 ∧ normUnits F K x = u :=
  tame_norm_unitFiltration_surjective_break_succ F K ht hres pi hpi hgen

/-! ## Characters of a finite unit quotient -/

private noncomputable def inverseMonoidHom
    {G C : Type*} [Group G] [CommGroup C] (f : G →* C) : G →* C :=
  { toFun := fun x => (f x)⁻¹
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [map_mul, mul_inv_rev]
      rw [mul_comm] }

@[simp]
private theorem inverseMonoidHom_apply
    {G C : Type*} [Group G] [CommGroup C] (f : G →* C) (x : G) :
    inverseMonoidHom f x = (f x)⁻¹ :=
  rfl

/-- The leading character of a quasi-character with triviality at the next layer. -/
noncomputable def leadingCharacter
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (χ : ContinuousQuasiChar F) {r : Nat}
    (htriv : QuasiCharTrivialOnUnitFiltration F χ (r + 1)) :
    UnitGradedPiece F r →* ℂˣ :=
  QuotientGroup.lift (unitFiltrationInside F (Nat.le_succ r))
    (χ.toMonoidHom.comp (unitFiltration F r).subtype) (by
      intro u hu
      rw [MonoidHom.mem_ker]
      exact htriv (u : Fˣ)
        ((mem_unitFiltrationInside F (Nat.le_succ r) u).1 hu))

@[simp]
theorem leadingCharacter_mk
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (χ : ContinuousQuasiChar F) {r : Nat}
    (htriv : QuasiCharTrivialOnUnitFiltration F χ (r + 1))
    (u : unitFiltration F r) :
    leadingCharacter χ htriv (unitGradedMk F r u) = χ u := by
  simp [leadingCharacter, unitGradedMk, unitFiltrationQuotientMk]

theorem transported_inverse_leading_character
    {G V C : Type*} [Group G] [Group V] [CommGroup C]
    (e : G ≃* V) (φ : G →* C) :
    let ψ := inverseMonoidHom (φ.comp e.symm.toMonoidHom)
    ∃ ψ : V →* C, ψ = inverseMonoidHom (φ.comp e.symm.toMonoidHom) ∧
      ∀ x : G, φ x * ψ (e x) = 1 := by
  let ψ : V →* C := inverseMonoidHom (φ.comp e.symm.toMonoidHom)
  refine ⟨ψ, rfl, ?_⟩
  intro x
  change φ x * (φ (e.symm (e x)))⁻¹ = 1
  rw [e.symm_apply_apply]
  exact mul_inv_cancel (φ x)

theorem leading_character_transport_cancels
    {T M : Type*} [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M]
    [Module.Free T M] [Module.Finite T M]
    {dT mxi : Nat}
    (N : UnitGradedPiece M mxi ≃* UnitGradedPiece T dT)
    (ξ : ContinuousQuasiChar M)
    (hξ : QuasiCharTrivialOnUnitFiltration M ξ (mxi + 1)) :
    ∃ ψ : UnitGradedPiece T dT →* ℂˣ, ∀ u : unitFiltration M mxi,
      leadingCharacter ξ hξ (unitGradedMk M mxi u) *
          ψ (N (unitGradedMk M mxi u)) = 1 := by
  obtain ⟨ψ, -, hψ⟩ := transported_inverse_leading_character N
    (leadingCharacter ξ hξ)
  exact ⟨ψ, fun u => hψ (unitGradedMk M mxi u)⟩

/-! ## The character-extension input, kept separate from cancellation -/

/--
The standard finite-quotient extension theorem needed by the manuscript.
This is an input about extending a finite quotient character to a continuous
quasi-character, not an input asserting cancellation or multiplicativity of a
chosen lift.  The latter is already part of the returned `ContinuousQuasiChar`.
-/
structure LeadingCharacterExtensionInput (T : Type*) [Field T]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T] where
  extend : ∀ (d : Nat) (ψ : UnitGradedPiece T d →* ℂˣ), ψ ≠ 1 →
    ∃ η : ContinuousQuasiChar T,
      IsMultiplicativeConductor T η (d + 1) ∧
        ∀ u : unitFiltration T d,
          η u = ψ (unitGradedMk T d u)

theorem exists_eta_of_leading_character_extension
    {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T]
    (E : LeadingCharacterExtensionInput T)
    {d : Nat} (ψ : UnitGradedPiece T d →* ℂˣ) (hψ : ψ ≠ 1) :
    ∃ η : ContinuousQuasiChar T,
      IsMultiplicativeConductor T η (d + 1) ∧
        ∀ u : unitFiltration T d,
          η u = ψ (unitGradedMk T d u) :=
  E.extend d ψ hψ

/-! ## Cancellation on the source layer -/

theorem cancelled_product_trivial_on_source_layer
    {T M : Type*} [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M]
    [Module.Free T M] [Module.Finite T M]
    {dT mxi : Nat}
    (N : UnitGradedPiece M mxi ≃* UnitGradedPiece T dT)
    (ξ : ContinuousQuasiChar M)
    (hξ : QuasiCharTrivialOnUnitFiltration M ξ (mxi + 1))
    (η : ContinuousQuasiChar T)
    (hη : ∀ u : unitFiltration T dT,
      η u = (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
        (unitGradedMk T dT u))
    (hmap : ∀ u : unitFiltration M mxi,
      normUnits T M (u : Mˣ) ∈ unitFiltration T dT)
    (hgraded : ∀ u : unitFiltration M mxi,
      N (unitGradedMk M mxi u) =
        unitGradedMk T dT ⟨normUnits T M (u : Mˣ), hmap u⟩) :
    QuasiCharTrivialOnUnitFiltration M (ξ * η.compNorm) mxi := by
  intro u hu
  let uu : unitFiltration M mxi := ⟨u, hu⟩
  have hN := hgraded uu
  have hlead := leadingCharacter_mk ξ hξ uu
  have heta := hη ⟨normUnits T M u, hmap uu⟩
  obtain ⟨ψ, hψeq, hψ⟩ := transported_inverse_leading_character N
    (leadingCharacter ξ hξ)
  have hcancel := hψ (unitGradedMk M mxi uu)
  rw [hψeq] at hcancel
  have hnorm : η (Units.map (Algebra.norm T) u) =
      (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
        (N (unitGradedMk M mxi uu)) := by
    change η (normUnits T M u) = _
    calc
      η (normUnits T M u) =
          (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
            (unitGradedMk T dT ⟨normUnits T M u, hmap uu⟩) := heta
      _ = (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
          (N (unitGradedMk M mxi uu)) := by rw [hN]
  rw [ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.compNorm_apply, hnorm]
  calc
    ξ u * (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
        (N (unitGradedMk M mxi uu)) =
      leadingCharacter ξ hξ (unitGradedMk M mxi uu) *
        (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
          (N (unitGradedMk M mxi uu)) := by rw [hlead]
    _ = 1 := hcancel

theorem cancelled_product_has_strictly_smaller_swan
    {T M : Type*} [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M]
    [Module.Free T M] [Module.Finite T M]
    {dT mxi : Nat}
    (N : UnitGradedPiece M mxi ≃* UnitGradedPiece T dT)
    (ξ : ContinuousQuasiChar M)
    (hξ : QuasiCharTrivialOnUnitFiltration M ξ (mxi + 1))
    (η : ContinuousQuasiChar T)
    (hη : ∀ u : unitFiltration T dT,
      η u = (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
        (unitGradedMk T dT u))
    (hmap : ∀ u : unitFiltration M mxi,
      normUnits T M (u : Mˣ) ∈ unitFiltration T dT)
    (hgraded : ∀ u : unitFiltration M mxi,
      N (unitGradedMk M mxi u) =
        unitGradedMk T dT ⟨normUnits T M (u : Mˣ), hmap u⟩) :
    multiplicativeConductorExponent M (ξ * η.compNorm) ≤ mxi := by
  exact (multiplicativeConductorExponent_isConductor M
    (ξ * η.compNorm)).minimal mxi
    (cancelled_product_trivial_on_source_layer N ξ hξ η hη hmap hgraded)

theorem cancelled_product_swan_lt_xi
    {T M : Type*} [Field T] [Field M]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra T M] [ValuativeExtension T M]
    [Module.Free T M] [Module.Finite T M]
    {dT mxi : Nat}
    (N : UnitGradedPiece M mxi ≃* UnitGradedPiece T dT)
    (ξ : ContinuousQuasiChar M)
    (hξ : QuasiCharTrivialOnUnitFiltration M ξ (mxi + 1))
    (hξexact : IsMultiplicativeConductor M ξ (mxi + 1))
    (η : ContinuousQuasiChar T)
    (hη : ∀ u : unitFiltration T dT,
      η u = (inverseMonoidHom (leadingCharacter ξ hξ |>.comp N.symm.toMonoidHom))
        (unitGradedMk T dT u))
    (hmap : ∀ u : unitFiltration M mxi,
      normUnits T M (u : Mˣ) ∈ unitFiltration T dT)
    (hgraded : ∀ u : unitFiltration M mxi,
      N (unitGradedMk M mxi u) =
        unitGradedMk T dT ⟨normUnits T M (u : Mˣ), hmap u⟩) :
    multiplicativeConductorExponent M (ξ * η.compNorm) <
      multiplicativeConductorExponent M ξ := by
  have hle := cancelled_product_has_strictly_smaller_swan
    N ξ hξ η hη hmap hgraded
  have hξexp := multiplicativeConductorExponent_eq_of_isConductor M ξ hξexact
  rw [hξexp]
  omega

/-! ## The manuscript's invariance contradiction -/

theorem leading_character_h_invariant_of_no_restore
    {T H : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Fintype H]
    (act : H → ContinuousMonoidHom Tˣ Tˣ)
    (η : ContinuousQuasiChar T) {d : Nat}
    (hη : IsMultiplicativeConductor T η (d + 1))
    (hconj : ∀ h, IsMultiplicativeConductor T
      (η.comp (act h)) (d + 1))
    (hnoRestore : ∀ h,
      ¬ IsMultiplicativeConductor T
        ((η.comp (act h)) * η⁻¹) (d + 1)) :
    ∀ h (u : unitFiltration T d),
      η (act h u) = η u := by
  intro h u
  by_contra hne
  have hnext : QuasiCharTrivialOnUnitFiltration T
      ((η.comp (act h)) * η⁻¹) (d + 1) := by
    intro v hv
    simp only [ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.compNorm_apply,
      ContinuousQuasiChar.inv_apply]
    rw [hη.trivial v hv, (hconj h).trivial v hv]
    simp
  have hprev : ¬ QuasiCharTrivialOnUnitFiltration T
      ((η.comp (act h)) * η⁻¹) d := by
    intro hprev
    apply hne
    have hh := hprev (u : Tˣ) u.property
    have heq : η (act h u) * (η u)⁻¹ = 1 := by
      change η (act h u) * (η u)⁻¹ = 1 at hh
      exact hh
    exact mul_inv_eq_one.mp heq
  exact hnoRestore h (IsMultiplicativeConductor.of_succ_boundary hnext hprev)

/-! ## Tame descent on the leading layer -/

theorem exists_mod_three_inverse_of_power_two'
    {n : Nat} (hpow : ∃ k : Nat, n = 2 ^ k) :
    ∃ a : Nat, a * n % 3 = 1 := by
  obtain ⟨k, rfl⟩ := hpow
  have hmod : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    induction k with
    | zero => left; norm_num
    | succ k ih =>
        rcases ih with ih | ih
        · right; simp [pow_succ, Nat.mul_mod, ih]
        · left; simp [pow_succ, Nat.mul_mod, ih]
  rcases hmod with hmod | hmod
  · exact ⟨1, by simpa [Nat.mul_mod, hmod]⟩
  · exact ⟨2, by simpa [Nat.mul_mod, hmod]⟩

theorem tame_descent_leading_character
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
    (hηtriv : QuasiCharTrivialOnUnitFiltration T η (dT + 1))
    (hηnontriv : ∃ u : unitFiltration T dT, η u ≠ 1)
    (hηcube : ∀ u : unitFiltration T dT, η u ^ 3 = 1) :
    ∃ a : Nat, a * Fintype.card H % 3 = 1 ∧
      ∃ χ : ContinuousQuasiChar F,
        (∀ u : unitFiltration F d, χ u = η (inc u) ^ a) ∧
        (∀ u : unitFiltration T dT,
          χ (norm u) = η u) := by
  obtain ⟨a, ha⟩ := exists_mod_three_inverse_of_power_two' hpow
  let χ : ContinuousQuasiChar F := (η.comp inc) ^ a
  refine ⟨a, ha, χ, ?_, ?_⟩
  · intro u
    simp [χ, ContinuousQuasiChar.pow_apply]
  · intro u
    have hprod : η (inc (norm u)) = η u ^ Fintype.card H := by
      rw [hinclude u, map_prod]
      simp_rw [hηinv]
      simp [pow_mul]
    rw [show χ (norm u) = η (inc (norm u)) ^ a by
      simp [χ, ContinuousQuasiChar.pow_apply], hprod]
    have hmod : ∃ q, a * Fintype.card H = 1 + 3 * q := by
      let q := (a * Fintype.card H) / 3
      refine ⟨q, ?_⟩
      have hqa := Nat.mod_add_div (a * Fintype.card H) 3
      omega
    obtain ⟨q, hq⟩ := hmod
    change (η u ^ Fintype.card H) ^ a = η u
    calc
      (η u ^ Fintype.card H) ^ a = η u ^ (Fintype.card H * a) := by
        rw [pow_mul]
      _ = η u ^ (a * Fintype.card H) := by rw [Nat.mul_comm]
      _ = η u ^ (1 + 3 * q) := by rw [hq]
      _ = η u * (η u ^ 3) ^ q := by rw [pow_add, ← pow_mul]; simp
      _ = η u := by rw [hηcube u]; simp

theorem tame_descent_extend_from_leading_layer
    {F T H : Type*} [Field F] [Field T]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Fintype H] [CommGroup H]
    (E : LeadingCharacterExtensionInput F)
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
  obtain ⟨a, ha, χ₀, hχ₀layer, hχ₀top⟩ := tame_descent_leading_character
    η hpow act hηinv inc norm hinclude hdepth hηtriv hηnontriv hηcube
  have hχ₀triv : QuasiCharTrivialOnUnitFiltration F χ₀ (d + 1) := by
    intro u hu
    have hinc := hdepth_succ ⟨u, hu⟩
    have hη := hηtriv (inc u) hinc
    have hlayer := hχ₀layer ⟨u, unitFiltration_antitone F (Nat.le_succ d) hu⟩
    rw [hlayer, hη]
    simp
  let ψ : UnitGradedPiece F d →* ℂˣ := leadingCharacter χ₀ hχ₀triv
  have hψ : ψ ≠ 1 := by
    intro hψ
    obtain ⟨u, hu⟩ := hηnontriv
    have hnormu : norm u ∈ unitFiltration F d := hnorm u
    have hlead := leadingCharacter_mk χ₀ hχ₀triv
      ⟨norm u, hnormu⟩
    have hzero : ψ (unitGradedMk F d ⟨norm u, hnormu⟩) = 1 := by
      simp [hψ]
    have hχzero : χ₀ (norm u) = 1 := by
      calc
        χ₀ (norm u) = ψ (unitGradedMk F d ⟨norm u, hnormu⟩) := hlead.symm
        _ = 1 := hzero
    exact hu ((hχ₀top u).symm.trans hχzero)
  obtain ⟨χ, hχcond, hχlead⟩ := E.extend d ψ hψ
  refine ⟨a, ha, χ, hχcond, ?_⟩
  intro u
  have hχ₀u : χ₀ (norm u) =
      ψ (unitGradedMk F d ⟨norm u, hnorm u⟩) := by
    exact (leadingCharacter_mk χ₀ hχ₀triv ⟨norm u, hnorm u⟩).symm
  calc
    χ (norm u) = ψ (unitGradedMk F d ⟨norm u, hnorm u⟩) :=
      hχlead ⟨norm u, hnorm u⟩
    _ = χ₀ (norm u) := hχ₀u.symm
    _ = η u := hχ₀top u

/-! ## Representation-theoretic boundary and iteration -/

theorem strict_swan_decrease_of_scaled_target
    {e c c' s : Nat} (he : 0 < e)
    (hscale : e * c' = s) (hbound : s < e * c) : c' < c := by
  by_contra hnot
  have hcc' : c ≤ c' := Nat.le_of_not_gt hnot
  have hmul : e * c ≤ e * c' := Nat.mul_le_mul_left e hcc'
  omega

structure SingleBreakTensorInput (X C : Type*) [Monoid C] where
  action : QuasiCharacterAction X C
  conductor : X → Nat
  special : X → Prop
  special_twist : ∀ x χ, special x ↔ special (action.act x χ)
  zero_is_special : ∀ x, conductor x = 0 → special x

structure SwanSingleBreakCertificate (X C : Type*) [Monoid C]
    extends SingleBreakTensorInput X C where
  /-- The single-break tensor theorem and tame Swan scaling, before cancelling
  the positive scale.  This is the exact representation-theoretic boundary;
  it is not the final one-step lowering statement. -/
  target_bound : ∀ x, 0 < conductor x → 3 ∣ conductor x →
    ∃ χ e s, 0 < e ∧
      e * conductor (action.act x χ) = s ∧
      s < e * conductor x

theorem iteration_from_swan_certificates
    {X C : Type*} [Monoid C]
    (D : SwanSingleBreakCertificate X C) {x : X} (hx : ¬ D.special x) :
    ∃ χ, PrimeToThreePositive (D.conductor (D.action.act x χ)) := by
  have lower : ∀ a, 0 < D.conductor a → 3 ∣ D.conductor a →
      ∃ χ, D.conductor (D.action.act a χ) < D.conductor a := by
    intro a ha hdiv
    obtain ⟨χ, e, s, he, hscale, hbound⟩ := D.target_bound a ha hdiv
    exact ⟨χ, strict_swan_decrease_of_scaled_target he hscale hbound⟩
  let R : X → X → Prop := fun a b => ∃ χ, D.action.act a χ = b
  have hR : Equivalence R := by
    exact twistRelated_equivalence
      { action := D.action
        conductor := D.conductor
        special := D.special
        special_twist := D.special_twist
        zero_is_special := D.zero_is_special
        one_step_lowering := lower }
  have hspecial : ∀ {a b}, R a b → (D.special a ↔ D.special b) := by
    intro a b hab
    obtain ⟨χ, rfl⟩ := hab
    exact D.special_twist a χ
  have hzero : ∀ a, D.conductor a = 0 → D.special a := D.zero_is_special
  have hlower : ∀ a, 0 < D.conductor a → 3 ∣ D.conductor a →
      ∃ b, R a b ∧ D.conductor b < D.conductor a := by
    intro a ha hdiv
    obtain ⟨χ, hχ⟩ := lower a ha hdiv
    exact ⟨D.action.act a χ, ⟨χ, rfl⟩, hχ⟩
  obtain ⟨b, hab, hb⟩ := conductor_lowering_avoids_zero
    D.conductor R hR D.special hspecial hzero hlower hx
  obtain ⟨χ, rfl⟩ := hab
  exact ⟨χ, hb⟩

end GL3LLC
