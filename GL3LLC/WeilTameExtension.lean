import GL3LLC.WeilDeterminantExtension
import GL3LLC.HighTwistRestriction
import GL3LLC.TameHighCoefficient

/-!
# Tame descent of a three-dimensional Weil representation

Irreducibility on upper wild inertia forces irreducibility on base inertia.
The prime-power rank then gives irreducibility on base wild inertia.
Comparing the exponents in the squared restriction formula recovers the
ramification factor of the Swan conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory DeterminantDescent CubicInductionConstant ArtinTraceCharacter
open EpsilonPower

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]

private theorem irreducible_of_wild (τ : FDRep ℂ (W T))
    (hw : irreducibleOnWildInertia T τ) : Irreducible T τ :=
  ⟨fun U hU => hw.1 U fun g _ => hU g.val, hw.2⟩

/-- Upper wild inertia maps into base inertia. No equality of wild
subgroups is needed to test invariant subspaces in this direction. -/
theorem inertia_of_wild_restriction (V : FDRep ℂ (W F)) (τ : FDRep ℂ (W T))
    (hw : irreducibleOnWildInertia T τ) (i : restrict F T V ≅ τ) :
    irreducibleOnInertia F V := by
  let L : V ≃ₗ[ℂ] τ := FDRep.isoToLinearEquiv i
  refine ⟨?_, by rw [L.finrank_eq]; exact hw.2⟩
  intro U hU
  let U' := U.comap L.symm.toLinearMap
  have hV (g : inertia T) (_ : g ∈ wildInertia T) (v : τ) (hv : v ∈ U') :
      τ.ρ g.val v ∈ U' := by
    have hg := small_inclusion F T ∅ g.val (by simpa using (mem_inertia T g.val).mp g.property)
    change L.symm (τ.ρ g.val v) ∈ U
    rw [FDRep.Iso.conj_ρ i]
    change L.symm (L (V.ρ (inclusion F T g.val) (L.symm v))) ∈ U
    rw [L.symm_apply_apply]
    exact hU _ hg _ hv
  have he : U = U'.comap L.toLinearMap := by
    ext x
    change x ∈ U ↔ L.symm (L x) ∈ U
    rw [L.symm_apply_apply]
  rw [he]
  rcases hw.1 U' hV with hv | hv
  · left
    rw [hv, Submodule.comap_bot, LinearEquiv.ker]
  · right
    rw [hv, Submodule.comap_top]

variable (hchar : residueCharacteristic F = 3) (ht : ¬ 3 ∣ Module.finrank F T)

include hchar ht in
/-- The determinant-prescribed extension is smooth and remains irreducible
on inertia and wild inertia. -/
theorem tame_extension (τ : FDRep ℂ (W T)) (hs : smooth T τ)
    (hr : Module.finrank ℂ τ = 3) (hw : irreducibleOnWildInertia T τ)
    (hinv : Invariant (inclusion F T) τ) (ω : W F →* ℂˣ)
    (hω : determinantCharacter τ = ω.comp (inclusion F T)) :
    ∃ V : FDRep ℂ (W F), smooth F V ∧ Module.finrank ℂ V = 3 ∧
      irreducibleOnWildInertia F V ∧ irreducibleOnInertia F V ∧ Irreducible F V ∧
      determinantCharacter V = ω ∧ Nonempty (restrict F T V ≅ τ) := by
  have hc : (Module.finrank F T).Coprime (Module.finrank ℂ τ) := by
    rw [hr, Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr ht
  obtain ⟨V, hsm, hi, ⟨i⟩, hdet, _⟩ := determinant_descent F T τ hs
    (irreducible_of_wild T τ hw) hinv ω hω.symm hc
  have hdim : Module.finrank ℂ V = 3 := (finrank_restrict_iso F T V τ i).symm.trans hr
  have hI := inertia_of_wild_restriction F T V τ hw i
  exact ⟨V,hsm,hdim,irreducible_wild_of_inertia F V hsm hI 1
    (by rw [hdim,hchar,pow_one]),hI,hi,hdet,⟨i⟩⟩

private theorem power_mul_nat (r : ℕ) (n : ℤ) (s : ℂ) :
    power F ((r:ℤ)*n) s = (power F n s)^r := by
  unfold power
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, Complex.cpow_nat_mul]

omit [IsGalois F T] [Module.Finite F T] in
private theorem power_residue_degree (n : ℤ) (s : ℂ) :
    power T n s = power F ((residueDegree F T : ℤ) * n) s := by
  have hcard : residueCard T = residueCard F ^ residueDegree F T := by
    have h : Nat.card (ResidueField T) = Nat.card (ResidueField F) ^ residueDegree F T := by
      rw [residueDegree_eq_finrank_residueField]
      exact Module.natCard_eq_pow_finrank
    letI := residueFieldFintype T
    letI := residueFieldFintype F
    rwa [residueCard, residueCard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  unfold power
  rw [hcard, Nat.cast_pow, Int.cast_mul, Int.cast_natCast, mul_assoc,
    Complex.natCast_cpow_natCast_mul]

omit [IsGalois F T] in
private theorem exponent_restriction (a b : ℂ) (ha : a ≠ 0) (m n : ℤ)
    (h : ∀ s, (a * power T m s)^2 = ((b * power F n s)^Module.finrank F T)^2) :
    m = (ramificationIndex F T : ℤ) * n := by
  have h' : ((2:ℕ):ℤ) * ((residueDegree F T : ℤ) * m) =
      ((2:ℕ):ℤ) * ((Module.finrank F T : ℤ) * n) := by
    apply exponent_recovery F (a := a^2) (b := (b^Module.finrank F T)^2) (pow_ne_zero _ ha)
    intro s
    rw [power_mul_nat, power_mul_nat F 2, power_mul_nat F (Module.finrank F T),
      ← power_residue_degree, ← mul_pow, ← mul_pow, ← mul_pow]
    exact h s
  have hc := mul_left_cancel₀ (by decide : ((2:ℕ):ℤ) ≠ 0) h'
  rw [finrank_eq_ramificationIndex_mul_residueDegree, Nat.cast_mul, mul_comm
    (ramificationIndex F T : ℤ), mul_assoc] at hc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (residueDegree_pos F T).ne') hc

include hchar ht in
/-- Squared restriction gives equality of the signed conductor exponents
after accounting for the two residue cardinalities. Passing to natural
numbers removes any possible negative part on both sides. -/
theorem swan_tame_restriction (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (V : FDRep ℂ (W F)) (hsm : smooth F V) (hwild : irreducibleOnWildInertia F V)
    (hr : 1 < Module.finrank ℂ V)
    (τ : FDRep ℂ (W T)) (hw : irreducibleOnWildInertia T τ) (i : restrict F T V ≅ τ) :
    swan T τ = ramificationIndex F T * swan F V := by
  let φ := traceAddCharData F T ψ
  have hφ : φ.conductor = -1 := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  have hτ := smooth_restrict_iso F T V τ i hsm
  have hdim : 1 < Module.finrank ℂ τ := by rw [finrank_restrict_iso F T V τ i]; exact hr
  let c := (langlandsConstant F T ψ : ℂ)^Module.finrank ℂ V
  have hc : c ≠ 0 := pow_ne_zero _ (langlandsConstant F T ψ).ne_zero
  have h : (artinConductor T τ : ℤ) - Module.finrank ℂ τ =
      (ramificationIndex F T : ℤ) * ((artinConductor F V : ℤ) - Module.finrank ℂ V) := by
    apply exponent_restriction F T (c * (central T τ φ : ℂ)) (central F V ψ : ℂ)
      (mul_ne_zero hc (central T τ φ).ne_zero)
    intro s
    have hs := restriction_square F T (by rwa [hchar]) ψ V hsm hwild hr s
    rw [epsilon_iso T _ _ (smooth_restrict F T V hsm) hτ i] at hs
    change (c * epsilon T τ φ s)^2 = _ at hs
    rw [epsilon, epsilon, hφ, hψ, mul_neg_one, mul_neg_one, ← sub_eq_add_neg,
      ← sub_eq_add_neg, ← mul_assoc] at hs
    exact hs
  rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul] at h
  rw [swan_of_irreducible T τ (irreducible_of_wild T τ hw) hdim,
    swan_of_irreducible F V (irreducible_of_wild F V hwild) hr, Nat.mul_sub_left_distrib]
  simpa only [Int.toNat_sub] using congrArg Int.toNat h

include hchar ht in
/-- Tame descent with the prescribed determinant and the recovered Swan
conductor of the extension. -/
theorem tame_extension_swan (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (τ : FDRep ℂ (W T)) (hs : smooth T τ)
    (hr : Module.finrank ℂ τ = 3) (hw : irreducibleOnWildInertia T τ)
    (hinv : Invariant (inclusion F T) τ) (ω : W F →* ℂˣ)
    (hω : determinantCharacter τ = ω.comp (inclusion F T))
    (m : ℕ) (hm : swan T τ = ramificationIndex F T * m) :
    ∃ V : FDRep ℂ (W F), smooth F V ∧ Module.finrank ℂ V = 3 ∧
      irreducibleOnWildInertia F V ∧ irreducibleOnInertia F V ∧ Irreducible F V ∧
      determinantCharacter V = ω ∧ Nonempty (restrict F T V ≅ τ) ∧ swan F V = m := by
  obtain ⟨V,hsm,hdim,hwild,hI,hi,hdet,⟨i⟩⟩ := tame_extension F T hchar ht τ hs hr hw hinv ω hω
  refine ⟨V,hsm,hdim,hwild,hI,hi,hdet,⟨i⟩,?_⟩
  have h := swan_tame_restriction F T hchar ht ψ hψ V hsm hwild
    (by rw [hdim]; decide) τ hw i
  exact Nat.mul_left_cancel (ramificationIndex_pos F T) (h.symm.trans hm)

end GL3LLC.LocalWeil
