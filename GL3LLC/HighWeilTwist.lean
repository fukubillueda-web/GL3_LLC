import GL3LLC.CyclicBreakDifferent
import GL3LLC.HighTwistRestriction
import GL3LLC.HighTwistDescentScalar
import GL3LLC.TameHighCoefficient

/-!
# Highly ramified twists for cubic Weil parameters after tame restriction

For the descent step square the two induction identities. The determinant
of the embedding permutation disappears from both of them. This gives
order dividing twice the extension degree for the error ratio. Its
three-primary order from the Deligne–Henniart congruence then suffices
without making a choice of refined Swan representative.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction CubicInductionConstant IwahoriDeterminantPhase
open ArtinTraceCharacter

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (hchar : residueCharacteristic F = 3) (ht : ¬ 3 ∣ Module.finrank F T)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
  (hr : Module.finrank ℂ V = 3) (m : ℕ) (hm : swan F V = m) (hp : ¬ 3 ∣ m)
  (ω : ContinuousQuasiChar F) (hω : determinantCharacter V = lift F ω)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hhigh : m < 2*d)
  (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F))

local notation "ψT" => traceAddCharData F T ψ

include hchar hs hi hr hm hω hd hhigh hc in
/-- The ratio has three-primary order at every s. -/
theorem high_ratio_primary (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    ∃ k : ℕ, (epsilon F (twist V (lift F ν.character)) ψ s *
      (ω c : ℂ) / lineEpsilon F ν ψ Γ s ^ 3) ^ (3 ^ k) = 1 := by
  obtain ⟨g,hg⟩ := (reciprocity F).1 c
  have hlin (u : Fˣ) (hu : u ∈ unitFiltration F d) :
      ν.character u = ψ.character ((recMap F g:F)*((u:F)-1)) := by
    rw [hg]
    exact hc.2 u (unitFiltration_antitone F (by omega) hu)
  have h := DeligneHenniart.congruence_irreducible F ψ V hs hi ν d hd (by omega)
    (by rw [hm, hr]; omega) g hlin Γ s
  rwa [hω, lift_apply, hg, hr, hchar] at h

include hchar ht hs hi hr hm hp hω hd hhigh hc in
/-- Prime-to-three descent of the high twist, with the upper twist
taken by the actual norm pullback. -/
theorem high_twist_descent (μ : LocalQuasiCharData T) (hμ : μ.character = ν.character.compNorm)
    (Γ : AdmissibleGamma F ν ψ) (Γ' : AdmissibleGamma T μ (ψT)) (s : ℂ)
    (hup : epsilon T (restrict F T (twist V (lift F ν.character))) (ψT) s =
      ((ω c:ℂ) ^ Module.finrank F T)⁻¹ * lineEpsilon T μ (ψT) Γ' s ^ 3) :
    epsilon F (twist V (lift F ν.character)) ψ s =
      (ω c:ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ 3 := by
  have hR := high_ratio_primary F hchar ψ V hs hi hr m hm ω hω ν d hd hhigh c hc Γ s
  have hB : lineEpsilon F ν ψ Γ s ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := hR
    rw [hz, zero_pow (by decide : (3:ℕ) ≠ 0), div_zero,
      zero_pow (by positivity)] at hk
    exact zero_ne_one hk
  have hcop : (Module.finrank ℂ V).Coprime (swan F V) := by
    rw [hr, hm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hp
  have hw := irreducible_wild F V ψ hs hi hcop 1 (by rw [hr,hchar,pow_one])
  have hV := restriction_square F T (by rwa [hchar]) ψ _
    (smooth_twist F V ν.character hs) (irreducible_wild_twist F V hw _)
    (by rw [finrank_twist,hr]; decide) s
  rw [finrank_twist,hr] at hV
  have hline := restriction_line_square F T hchar ψ ν d hd c hc ht (by omega)
    μ hμ Γ Γ' s
  exact HighTwistDescentScalar.descend ht (ω c).ne_zero hB rfl hR hV hline hup

section Cyclic

variable (M : Type) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra T M] [ValuativeExtension T M]
  [Module.Finite T M] [IsGalois T M]
  (hdeg : Module.finrank T M = 3) (hres : residueDegree T M = 1)
  (b : ℕ) (hb : 0 < b) (he : ramificationIndex F T * m = 4*b)
  (π : ringOfIntegers M) (hπ : (ValuativeRel.valuation M).IsUniformizer (π:M))
  (hdiff : ord M (Polynomial.aeval (π:M) (Polynomial.derivative (minpoly T (π:M)))) =
    ((2*(b:ℤ)+2:ℤ):WithTop ℤ))
  (χ : ContinuousQuasiChar M) (hχ : IsMultiplicativeConductor M χ (2*b+1))
  (hiT : Nonempty (restrict F T V ≅ induced T M χ))

include ht hchar hψ hs hi hr hm hp hd hhigh hdeg hres hb he hπ hdiff hχ hiT

include hω hc in
/-- Weil identity for any ordinary coefficient and every s, with the
break encoded by the different of the cyclic cubic. -/
theorem high_weil_at (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist V (lift F ν.character)) ψ s =
      (ω c:ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ 3 := by
  obtain ⟨i⟩ := hiT
  let e := ramificationIndex F T
  have hlarge : 2*b < e*d := by
    have h := Nat.mul_lt_mul_of_pos_left hhigh (ramificationIndex_pos F T)
    rw [he, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at h
    change 4*b < 2*(e*d) at h
    omega
  have hcharT : residueCharacteristic T = 3 := by
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  have hψT := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  obtain ⟨μ,hμ,hμd,hμlin⟩ := TameHighCoefficient.exists_pullback F T hchar ht ψ hψ
    e rfl ν d hd (by omega) c hc
  obtain ⟨Γ'⟩ := AdmissibleGamma.exists_admissible (F := T) (χ := μ) (ψ := ψT)
  apply high_twist_descent F T hchar ht ψ V hs hi hr m hm hp ω hω ν d hd hhigh c hc
    μ hμ Γ Γ' s
  let t := Units.map (algebraMap F T).toMonoidHom c
  have htlin : TwistCoefficient T (ψT) μ (t:T) := hμlin
  have heq := CyclicHighNorm.cyclic_induced_high T M hdeg hres hcharT b hb π hπ
    hdiff (ψT) hψT μ (e*d) hμd hlarge t htlin χ hχ Γ' s
  obtain ⟨j⟩ := restrict_twist_iso F T V _ i ν.character
  have hh := epsilon_iso T _ _ (smooth_restrict F T _ (smooth_twist F V ν.character hs))
    (smooth_twist T _ _ (smooth_induced T M χ)) j (ψT) s
  rw [← hμ] at hh
  obtain ⟨τ,hτ⟩ := determinant_lift T _ (smooth_induced T M χ)
  have hdet : χ (Units.map (algebraMap T M).toMonoidHom t) = τ t := by
    obtain ⟨g,hg⟩ := (reciprocity T).1 t
    have hv := determinant_induced_of_odd T M (by rw [hdeg]; decide) χ g
    rwa [hτ, lift_apply, hg, eq_comm] at hv
  have hτc : τ t = ω c ^ Module.finrank F T :=
    determinant_restrict_base F T V _ i ω τ hω hτ c
  rw [hh, heq, hdet, hτc, Units.val_pow_eq_pow_val]

/-- The coefficient, determinant, conductor and epsilon factor for the
given representation. Both character and denominator choices are made
in the original field. -/
theorem high_weil :
    ∃ (ω : ContinuousQuasiChar F) (c : Fˣ), determinantCharacter V = lift F ω ∧
      ord F (c:F) = ((-(d:ℤ)):WithTop ℤ) ∧ TwistCoefficient F ψ ν (c:F) ∧
      swan F (twist V (lift F ν.character)) = 3*d ∧
      ∀ (Γ : AdmissibleGamma F ν ψ) (s : ℂ),
        epsilon F (twist V (lift F ν.character)) ψ s =
          (ω c:ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ 3 := by
  obtain ⟨ω,hω⟩ := determinant_lift F V hs
  obtain ⟨x,hx⟩ := exists_twistCoefficient F hchar ψ hψ ν
  have ho : ord F x = ((-(d:ℤ)):WithTop ℤ) := by
    have hh := (hx.1.resolve_left (fun h => by omega)).2
    rwa [hd, Nat.add_sub_cancel] at hh
  let t := Units.mk0 x ((ord_ne_top_iff F).mp (by rw [ho]; simp))
  have hv := high_weil_at F T hchar ht ψ hψ V hs hi hr m hm hp ω hω ν d hd hhigh
    t hx M hdeg hres b hb he π hπ hdiff χ hχ hiT
  refine ⟨ω,t,hω,ho,hx,?_,hv⟩
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := ν) (ψ := ψ)
  have hd' : ν.conductor - 1 = d := by omega
  have hA := artin_of_power F (twist V (lift F ν.character)) ψ hψ
    ((ω t:ℂ)⁻¹ * deltaFinite ν ψ Γ ^ 3) (3*d) (by
      intro s
      rw [hv Γ s, lineEpsilon_cube F ψ hψ ν (by omega) Γ s, hd', mul_assoc])
  rw [swan_of_irreducible F _ (CubicWeil.irreducible_twist F _ _ hi)
    (by rw [finrank_twist,hr]; decide), hA, Nat.add_sub_cancel]

omit hres hπ hdiff in
/-- The Weil assertion of lem:cyclic-equality-high, with the break
given directly by the lower filtration of the cyclic cubic. -/
theorem cyclic_equality_high
    (hnontriv : ∃ g ∈ lowerSet T M b, g ≠ 1)
    (htriv : ∀ g ∈ lowerSet T M (b + 1), g = 1) :
    ∃ (ω : ContinuousQuasiChar F) (c : Fˣ), determinantCharacter V = lift F ω ∧
      ord F (c:F) = ((-(d:ℤ)):WithTop ℤ) ∧ TwistCoefficient F ψ ν (c:F) ∧
      swan F (twist V (lift F ν.character)) = 3*d ∧
      ∀ (Γ : AdmissibleGamma F ν ψ) (s : ℂ),
        epsilon F (twist V (lift F ν.character)) ψ s =
          (ω c:ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ 3 := by
  have hcharT : residueCharacteristic T = 3 := by
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  letI : CharP (ResidueField T) 3 := by
    rw [← hcharT]
    exact ringChar.charP _
  obtain ⟨hrM,x,hx,hord⟩ := cubic_break_different T M hdeg b hb hnontriv htriv
  exact high_weil F T hchar ht ψ hψ V hs hi hr m hm hp ν d hd hhigh M hdeg hrM b hb he
    x hx hord χ hχ hiT

end Cyclic

end GL3LLC.LocalWeil
