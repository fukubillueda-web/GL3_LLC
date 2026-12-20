import GL3LLC.DeepNormalForm
import GL3LLC.BoundaryLinear

/-!
# The conductor range of an automorphic self-twist

Transporting the inducing model along an actual equivalence lets us
compute the factors of the same twisted representation twice. The Swan
exponent excludes high twists. At Swan exponent zero the central epsilon
factor forces the twist to be trivial at the norm of the parameter.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CompactInducedLine

/-- Transport a realization of compact induction along a representation
equivalence, preserving the subgroup and inducing character. -/
theorem IsInduced.of_equiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {I : Subgroup G} {χ : I →* ℂˣ}
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (h : IsInduced I χ ρ)
    (he : Nonempty (Representation.Equiv ρ σ)) : IsInduced I χ σ := by
  obtain ⟨e⟩ := he
  obtain ⟨f, hf⟩ := h
  refine ⟨e.symm.toLinearEquiv.trans f, fun g v => ?_⟩
  have ht := Representation.IntertwiningMap.isIntertwining σ ρ e.symm.toIntertwiningMap g v
  exact (congrArg f ht).trans (hf g _)

end GL3LLC.CompactInducedLine

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CompactInducedLine Section17Supercuspidal
open Section17ClassicalDepth IwahoriDeterminantPhase EpsilonPower LocalCorrectionCharacter

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (A : CubicParameter F m) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)
  (ρ : Representation ℂ (Group3 F) V) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (ν : LocalQuasiCharData F)
  (he : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))

include hmodel he in
theorem self_twist_model : A.Model ψ (twist F ρ ν.character) ξ := by
  obtain ⟨ha, I, χ, ht, hi⟩ := hmodel
  exact ⟨ha, I, χ, ht, hi.of_equiv he⟩

include hmodel he in
/-- The scalar t acts by the same character on the two realizations
and its determinant is t³. -/
theorem self_twist_cube : ν.character ^ 3 = 1 := by
  obtain ⟨_, I, χ, ht, hi⟩ := hmodel
  obtain ⟨v, l, hv, _⟩ := exists_coefficient I χ ρ hi
  have hv0 : v ≠ 0 := by
    intro hz
    have h := hv 1
    rw [hz, map_zero, map_zero, coeff_one] at h
    exact zero_ne_one h
  apply ContinuousMonoidHom.ext
  intro t
  have hdet : normUnits F A.E (A.scalarUnits t) = t ^ 3 := by
    apply Units.ext
    rw [coe_normUnits, norm_apply, Units.val_pow_eq_pow_val]
    change Algebra.norm F (algebraMap F A.E (t : F)) = _
    rw [Algebra.norm_algebraMap, A.degree]
  have hu := central_character F A.E A.degree A.res A.pi A.uniformizer ψ m A.β ξ I χ ht
    (twist F ρ ν.character) (hi.of_equiv he) t v
  dsimp only at hu
  rw [twist_apply, det_embUnit, central_character F A.E A.degree A.res A.pi A.uniformizer
    ψ m A.β ξ I χ ht ρ hi t v, hdet, map_pow] at hu
  have hw : (ξ (A.scalarUnits t) : ℂ) • v ≠ 0 := smul_ne_zero (Units.ne_zero _) hv0
  rw [ContinuousMonoidHom.pow_apply]
  apply Units.ext
  apply smul_left_injective ℂ hw
  exact hu.trans (one_smul ℂ _).symm

include hchar in
/-- Each residue unit has a cube root. Thus a tame character whose
cube is one is already trivial on all integral units. -/
theorem tame_cubic_unramified (hcube : ν.character ^ 3 = 1)
    (hd : ν.conductor - 1 = 0) : QuasiCharTrivialOnUnitFiltration F ν.character 0 := by
  letI : CharP (ResidueField F) 3 := by
    have hc : ringChar (ResidueField F) = 3 := hchar
    exact hc ▸ ringChar.charP _
  intro x hx
  let u : unitGroup F := ⟨x, hx⟩
  obtain ⟨a, ha⟩ : ∃ a : ResidueField F, a ^ 3 = (residueUnits F u : ResidueField F) := by
    simpa only [frobenius_def] using
      surjective_frobenius (ResidueField F) 3 (residueUnits F u : ResidueField F)
  have ha0 : a ≠ 0 := by
    intro hz
    apply (residueUnits F u).ne_zero
    rw [← ha, hz]
    norm_num
  let z := Units.mk0 a ha0
  let t := teichmullerLocalUnits F z
  have ht : u / t ^ 3 ∈ (residueUnits F).ker := by
    rw [MonoidHom.mem_ker, map_div, map_pow, residueUnits_teichmullerLocalUnits, div_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact ha.symm
  rw [residueUnits_ker] at ht
  have hd' := (mem_unitFiltrationInside F (show 0 ≤ 1 by omega) _).mp ht
  have hv := ν.isConductor.trivial _ (unitFiltration_antitone F (by omega) hd')
  change ν.character (x / t.val ^ 3) = 1 at hv
  rw [map_div, map_pow, ← ContinuousMonoidHom.pow_apply, hcube] at hv
  exact (div_eq_one.mp hv)

private theorem zero_coefficient (hd : ν.conductor - 1 = 0) : TwistCoefficient F ψ ν 0 := by
  refine ⟨Or.inl ⟨hd, rfl⟩, fun u hu => ?_⟩
  rw [ν.isConductor.trivial _ (unitFiltration_antitone F (by omega) hu),
    zero_mul, ContinuousAddChar.map_zero_eq_one]

private theorem trivial_twist : twist F ρ (trivialQuasiCharData F).character = ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  rw [twist_apply]
  exact one_smul ℂ _

include hmodel he hψ hchar hp

/-- The model transported to the determinant twist still has Swan m. -/
theorem self_twist_upper : 3 * (ν.conductor - 1) < m := by
  have hm : 0 < m := by omega
  obtain ⟨_, I, χ, ht, hi⟩ := hmodel
  have hs := (all_automorphic_twists F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β
    A.order ξ I χ ht ρ hi ν hchar hp).1
  have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm hp ψ hψ
    hchar A.β A.order ξ I χ ht ρ hi
  have ht' := model_swan F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β A.order
    ξ I χ ht (twist F ρ ν.character) (hi.of_equiv he) (supercuspidal_twist F ρ hρ ν) hchar hp
  rw [ht', CubicStationaryArithmetic.S] at hs
  omega

/-- At Swan zero both core formulas have the same Gaussian and trace
phase. Cancellation at s = 1/2 leaves only the value at Nm(β). -/
theorem self_twist_norm (hd : ν.conductor - 1 = 0) : ν.character A.normUnit = 1 := by
  have hm : 0 < m := by omega
  obtain ⟨_, I, χ, ht, hi⟩ := hmodel
  have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm hp ψ hψ
    hchar A.β A.order ξ I χ ht ρ hi
  let σ := twist F ρ ν.character
  let ν₀ := trivialQuasiCharData F
  have hd₀ : ν₀.conductor - 1 = 0 := rfl
  have hx : (A.paramUnit : A.E) = A.β + algebraMap F A.E 0 := by rw [map_zero, add_zero]; rfl
  have h1 := core_value F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β A.order ξ I χ
    ht ρ hi hρ ν 0 (zero_coefficient ψ ν hd) A.paramUnit hx hchar hp (by omega) (1 / 2)
  have h0 := core_value F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β A.order ξ I χ
    ht σ (hi.of_equiv he) (supercuspidal_twist F ρ hρ ν) ν₀ 0 (zero_coefficient ψ ν₀ hd₀)
    A.paramUnit hx hchar hp (by omega) (1 / 2)
  have hmultip : (ν.character A.normUnit : ℂ) * C F A.E ψ A.β ξ ν 0 A.paramUnit =
      C F A.E ψ A.β ξ ν₀ 0 A.paramUnit := by
    have hn : normUnits F A.E A.paramUnit = A.normUnit := Units.ext rfl
    have ht0 : (ν₀.character A.normUnit : ℂ) = 1 := rfl
    rw [C, C, hn, ht0]
    field_simp [(ν.character A.normUnit).ne_zero]
  have hnz : epsilon F σ ψ (1 / 2) ≠ 0 := by
    rw [epsilon, power_half, mul_one]
    exact Units.ne_zero _
  apply Units.ext
  apply mul_right_cancel₀ hnz
  change (ν.character A.normUnit : ℂ) * epsilon F σ ψ (1 / 2) =
    1 * epsilon F σ ψ (1 / 2)
  rw [one_mul]
  rw [trivial_twist σ] at h0
  exact (congrArg (fun c => (ν.character A.normUnit : ℂ) * c) h1).trans
    (by rw [← mul_assoc, ← mul_assoc, hmultip]; exact h0.symm)

/-- Every self-twist has cube one and Swan exponent below m/3.
The only self-twist of Swan exponent zero is the identity. -/
theorem self_twist_range :
    ν.character ^ 3 = 1 ∧ 3 * (ν.conductor - 1) < m ∧
      (ν.character ≠ 1 → 0 < ν.conductor - 1) := by
  have hc := A.self_twist_cube ψ ρ ξ hmodel ν he
  refine ⟨hc, A.self_twist_upper ψ hψ hchar hp ρ ξ hmodel ν he, ?_⟩
  intro hne
  apply Nat.pos_of_ne_zero
  intro hd
  apply hne
  have hu := tame_cubic_unramified hchar ν hc hd
  have hn := A.self_twist_norm ψ hψ hchar hp ρ ξ hmodel ν he hd
  let pi := integralNorm F A.E A.pi
  have hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F) := by
    rw [show (pi : F) = Algebra.norm F (A.pi : A.E) from coe_integralNorm F A.E A.pi]
    exact CubicNormResidue.norm_uniformizer F A.E A.res _ A.uniformizer
  let p := unitGroupUniformizerUnit F pi hpi
  have hprod : A.normUnit * p ^ m ∈ unitFiltration F 0 := by
    rw [unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, Units.val_mul,
      Units.val_pow_eq_pow_val, ord_mul, ord_pow,
      show ord F (A.normUnit : F) = _ from A.norm_order,
      show ord F (p : F) = 1 from ord_uniformizer F hpi]
    simp
  have hm := hu _ hprod
  rw [map_mul, map_pow, hn, one_mul] at hm
  have hp1 : ν.character p = 1 := by
    apply (pow_eq_one_iff_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr hp)).mp
    exact ⟨by rw [← ContinuousMonoidHom.pow_apply, hc]; rfl, hm⟩
  apply ContinuousMonoidHom.ext
  intro t
  rw [← unitGroupUnitPart_decomposition F pi hpi t, map_mul, map_zpow, hp1, one_zpow,
    hu _ (unitGroupUnitPart F pi hpi t).property, one_mul]
  rfl

end GL3LLC.CubicParameter
