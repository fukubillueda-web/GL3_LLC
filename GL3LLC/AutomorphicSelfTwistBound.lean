import GL3LLC.AutomorphicTwistUnit
import GL3LLC.AutomorphicTwistSubgroup
import GL3LLC.AutomorphicLeadingRoot

/-!
# Exact depth and leading equation of an automorphic self-twist

For d below b, triviality at the d-th unit layer contradicts the
conductor calculation for the cubic norm. At and above b the test
element 1 + zβ² gives the full phase by the rank-one trace calculation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriUnits Section17IwahoriPowers
open IwahoriDeterminantPhase CubicIwahoriBasis StationaryQuadraticConductor

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V]
  {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m) (b : ℕ) (hm : m = 4*b)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : 2*(b:ℤ) < 3*e)
  (N s : F) (hA : A.Depressed N s) (hs : s ∈ lattice F (-2*(b:ℤ)))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hchar : residueCharacteristic F = 3) (had : A.IsAdapted ψ)
  (ρ : Representation ℂ (Group3 F) V) (ξ : ContinuousQuasiChar A.E)
  (hmodel : A.Model ψ ρ ξ) (ν : LocalQuasiCharData F)
  (htw : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))
  (d : ℕ) (hν : ν.conductor = d+1) (hd0 : 0 < d) (hd : 3*d < m)
  (c : F) (hc : ord F c = ((-(d:ℤ):ℤ):WithTop ℤ)) (hlin : TwistCoefficient F ψ ν c)

local notation "L" => (m-3*d : ℕ)
local notation "R" => (min (3*(m-3*d)) (2*b+(m-3*d)) : ℕ)
local notation "C" => A.translation hp c


variable [Algebra.IsSeparable F A.E] (w : ℕ) (hdiff : A.HasDifferent w) (hw : 2*b ≤ w)

include hp hm he hlt hA hs hψ hchar had hmodel htw hν hd0 hd hc hlin hdiff hw

/-- Once the two depths meet the adapted layer and the denominator
error is negligible, only the additive trace remains. -/
theorem self_twist_phase (j : ℕ) (hj : 0 < j) (hf : 2*b ≤ L+j)
    (hM : m+1 ≤ R+2*j) (y : A.Eˣ) (hy : y ∈ unitFiltration A.E j) :
    ν.character (normUnits F A.E y) =
      ψ.character (A.matrix * ((C⁻¹).val * A.embed (y:A.E) * (C).val -
        A.embed (y:A.E))).trace := by
  have hr := A.self_twist_precision hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin
  obtain ⟨ht,hD,hyH,hX,hθ⟩ := A.translation_unit hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin j hj y hy
  let a := A.translate hp (-c) (y:A.E) - (y:A.E)
  have hz : InIwahoriPower F ((R:ℤ)+j)
      ((C⁻¹ * A.unitEmb y * C).val - A.embed (y:A.E) - A.embed a) := by
    unfold a
    rw [map_sub, sub_sub_sub_cancel_right]
    exact hD
  exact hθ.symm.trans (A.translated_phase hp b hm ψ hψ had w hdiff hw j hj y hy hyH _ hX a
    (lattice_antitone A.E (by omega) ht) (inIwahoriPower_antitone F (by omega) hz)
    (inIwahoriPower_antitone F (by omega) hz))

/-- A smaller positive Swan exponent is impossible. -/
theorem self_twist_lower : b ≤ d := by
  by_contra! hlow
  have hcond := AutomorphicLowNorm.low_norm F A.E A.degree A.res hchar w b hw A.pi
    A.uniformizer hdiff ν d hν hd0 hlow
  apply hcond.not_trivialOnPredecessor
  intro y hy
  have hv := A.self_twist_phase hp b hm e he hlt N s hA hs ψ hψ hchar had ρ ξ hmodel
    ν htw d hν hd0 hd c hc hlin w hdiff hw d hd0 (by omega) (by omega) y hy
  obtain ⟨ht,hD,_⟩ := A.translation_unit hp b hm e he hlt N s hA hs ψ hψ hchar had
    ρ ξ hmodel ν htw d hν hd0 hd c hc hlin d hd0 y hy
  refine hv.trans (A.translated_phase_trivial b hm ψ hψ w hdiff hw _ _
    (lattice_antitone A.E (by omega) ht) ?_)
  rw [map_sub, sub_sub_sub_cancel_right]
  exact inIwahoriPower_antitone F (by omega) hD

/- The character is insensitive to replacing −zc³ by 2zc³. -/
omit hp hm hA hs hchar had hmodel htw hν hd0 hd hlin hdiff hw [Algebra.IsSeparable F A.E] in
private theorem test_phase_sign (z : F) (hz : z ∈ lattice F (3*(d:ℤ))) :
    ψ.character (-z * c^3) = ψ.character (2*z*c^3) := by
  have hcube : c^3 ∈ lattice F (-3*(d:ℤ)) := by
    rw [mem_lattice, ord_pow, hc, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    norm_num
  have hu := mul_mem_lattice F ((mem_lattice F).mpr he.ge) (mul_mem_lattice F hz hcube)
  have hv := (ψ.trivialOnLattice_iff _).mpr (by omega) _ hu
  rw [show 2*z*c^3 = -z*c^3 + 3*(z*c^3) by ring, ContinuousAddChar.map_add_eq_mul,
    hv, mul_one]

/-- The quadratic test is valid at all depths d ≥ b. -/
theorem self_twist_test (hle : b ≤ d) (z : F) (hz : z ∈ lattice F (3*(d:ℤ)))
    (y : A.Eˣ) (hy : (y:A.E) = 1 + algebraMap F A.E z * A.β^2) :
    ν.character (normUnits F A.E y) = ψ.character (2*z*c^3) := by
  let j := 9*d - 2*m
  have hj : 0 < j := by unfold j; omega
  have hyj : y ∈ unitFiltration A.E j := by
    rw [show j = (j-1)+1 by omega, mem_unitFiltration_succ_iff_sub_mem_lattice,
      hy, add_sub_cancel_left]
    exact lattice_antitone A.E (by unfold j; omega) (A.test_depth d z hz)
  have hv := A.self_twist_phase hp b hm e he hlt N s hA hs ψ hψ hchar had ρ ξ hmodel
    ν htw d hν hd0 hd c hc hlin w hdiff hw j hj (by unfold j; omega)
    (by unfold j; omega) y hyj
  rw [hy, A.translation_test_trace hp N s hA c z] at hv
  exact hv.trans (test_phase_sign b e he hlt ψ hψ d c hc z hz)

/-- Every nontrivial self-twist has Swan b. The equality of local
phases holds for the given ordinary linearizer, without choosing
a canonical representative. -/
theorem self_twist_exact :
    d = b ∧ ∀ z : F, z ∈ lattice F ((3*b:ℕ):ℤ) →
      ψ.character (c * (-2*s*z + N^2*z^3)) = ψ.character (2*z*c^3) := by
  have hlo := A.self_twist_lower hp b hm e he hlt N s hA hs ψ hψ hchar had ρ ξ hmodel
    ν htw d hν hd0 hd c hc hlin w hdiff hw
  have ht := A.self_twist_test hp b hm e he hlt N s hA hs ψ hψ hchar had ρ ξ hmodel
    ν htw d hν hd0 hd c hc hlin w hdiff hw hlo
  obtain ⟨hle,h⟩ := A.test_norm hp b (by omega) hm N s hA (A.depressed_norm_order hp N s hA)
    hs ψ hψ hchar ν d hν c hc hlin ht
  exact ⟨hle.antisymm hlo,h (hle.antisymm hlo)⟩

end GL3LLC.CubicParameter

namespace GL3LLC.CubicParameter

open GodementJacquet IwahoriDeterminantPhase CubicTwistResidue CubicResidueData
open AutomorphicLeadingRoot ResidualCharThree

variable {F V : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CharP (ResidueField F) 3]
  [AddCommGroup V] [Module ℂ V] {m : ℕ}
  (A : CubicParameter F m) (b : ℕ) (hb : ¬ 3 ∣ b) (hm : m = 4*b)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : 2*(b:ℤ) < 3*e)
  (N s : F) (hA : A.Depressed N s) (hs : s = 0 ∨ ord F s = ((-((2*b:ℕ):ℤ):ℤ):WithTop ℤ))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ε : ResidueField F) (hε : ε^2 = 1)
  (hred : ∀ x : ringOfIntegers F, ψ.character (x:F) =
    absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (ε * residueMap F x))
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))

include hb hm in
private theorem four_prime : ¬ 3 ∣ m := by
  rw [hm, Nat.prime_three.dvd_mul]
  exact not_or.mpr ⟨by decide,hb⟩

omit [CharZero F] [CharP (ResidueField F) 3] in
include hs in
theorem second_bound : s ∈ lattice F (-((2*b:ℕ):ℤ)) := by
  rcases hs with rfl | ho
  · simp
  · exact (mem_lattice F).mpr ho.ge

include hb hm he hlt hA hs hψ hε hred had hmodel hϖ

set_option maxHeartbeats 750000 in
/-- All ordinary linearizers at a nontrivial self-twist give the
graded equation. The different is computed from the depressed cubic.
No extra conductor assumption on the inducing character is needed. -/
theorem self_twist_leading (ν : LocalQuasiCharData F) (hn : ν.character ≠ 1)
    (htw : Nonempty (Representation.Equiv ρ (twist F ρ ν.character)))
    (c : F) (hlin : TwistCoefficient F ψ ν c) :
    ν.conductor = b+1 ∧ ∃ hc : ord F c = ((-(b:ℤ):ℤ):WithTop ℤ),
      let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
      let S := residueMap F (scaledSecond F b ϖ hϖ s (second_bound b s hs))
      let B := residueMap F (leadingUnit F ϖ hϖ m N
        (A.depressed_norm_order (four_prime b hb hm) N s hA))
      γ^9 + S^3*γ^3 + B^2*γ = 0 := by
  have hp := four_prime b hb hm
  have hchar : residueCharacteristic F = 3 := ringChar.eq (ResidueField F) 3
  obtain ⟨_,hhigh,hpos⟩ := A.self_twist_range ψ hψ hchar hp ρ ξ hmodel ν htw
  have hd := hpos hn
  have hc := (hlin.1.resolve_left (fun h => by omega)).2
  have hw : ∃ w, A.HasDifferent w ∧ 2*b ≤ w := by
    have hv := A.depressed_different hp hchar e he N s hA (by omega)
    rcases hs with hz | ho
    · obtain ⟨w,hw,hw'⟩ := hv.1 hz
      exact ⟨w,hw,by omega⟩
    · exact ⟨2*b,hv.2 _ (by omega) ho, le_rfl⟩
  obtain ⟨w,hD,hw⟩ := hw
  have hs' : s ∈ lattice F (-2*(b:ℤ)) := by simpa using second_bound b s hs
  obtain ⟨hdb,hphase⟩ := A.self_twist_exact hp b hm e he hlt N s hA hs' ψ hψ hchar had
    ρ ξ hmodel ν htw (ν.conductor-1) (by omega) hd hhigh c hc hlin w hD hw
  rw [hdb] at hc
  refine ⟨by omega,hc,?_⟩
  subst m
  exact leading_root F b ϖ hϖ ψ ε hε hred s (second_bound b s hs) N
    (A.depressed_norm_order hp N s hA) c hc hphase

set_option maxHeartbeats 950000 in
/-- Proposition source-self-twist-bound. The subgroup here consists of
actual determinant twists equivalent to the given representation. -/
theorem source_self_twist_bound :
    (∀ ν : LocalQuasiCharData F, ν.character ≠ 1 →
      Nonempty (Representation.Equiv ρ (twist F ρ ν.character)) →
      IsMultiplicativeConductor F ν.character (b+1) ∧
      ∃ c : F, ∃ hc : ord F c = ((-(b:ℤ):ℤ):WithTop ℤ),
        TwistCoefficient F ψ ν c ∧
        let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
        let S := residueMap F (scaledSecond F b ϖ hϖ s (second_bound b s hs))
        let B := residueMap F (leadingUnit F ϖ hϖ m N
          (A.depressed_norm_order (four_prime b hb hm) N s hA))
        γ^9 + S^3*γ^3 + B^2*γ = 0) ∧
    (∀ ν ν' : LocalQuasiCharData F, ν.character ≠ 1 → ν'.character ≠ 1 →
      Nonempty (Representation.Equiv ρ (twist F ρ ν.character)) →
      Nonempty (Representation.Equiv ρ (twist F ρ ν'.character)) →
      ∀ (c c' : F) (hc : ord F c = ((-(b:ℤ):ℤ):WithTop ℤ))
        (hc' : ord F c' = ((-(b:ℤ):ℤ):WithTop ℤ)),
      TwistCoefficient F ψ ν c → TwistCoefficient F ψ ν' c' →
      (ν.character = ν'.character ↔ residueMap F (leadingUnit F ϖ hϖ b c hc) =
        residueMap F (leadingUnit F ϖ hϖ b c' hc'))) ∧
    Finite (AutomorphicSelfTwist.X F ρ) ∧ Nat.card (AutomorphicSelfTwist.X F ρ) ≤ 9 := by
  have hb0 : 0 < b := by omega
  let S := residueMap F (scaledSecond F b ϖ hϖ s (second_bound b s hs))
  let B := residueMap F (leadingUnit F ϖ hϖ m N
    (A.depressed_norm_order (four_prime b hb hm) N s hA))
  suffices hx : ∀ ν : LocalQuasiCharData F, ν.character ≠ 1 →
      Nonempty (Representation.Equiv ρ (twist F ρ ν.character)) →
      IsMultiplicativeConductor F ν.character (b+1) ∧
      ∃ c : F, ∃ hc : ord F c = ((-(b:ℤ):ℤ):WithTop ℤ),
        TwistCoefficient F ψ ν c ∧
        let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
        γ^9 + S^3*γ^3 + B^2*γ = 0 from
    ⟨hx,AutomorphicSelfTwist.eq_iff_leading_eq F ρ b hb0 ψ hψ ϖ hϖ S B hx,
      AutomorphicSelfTwist.card_le_nine F ρ b hb0 ψ hψ ϖ hϖ S B hx⟩
  intro ν hn htw
  obtain ⟨c,hl⟩ := exists_twistCoefficient F (ringChar.eq (ResidueField F) 3) ψ hψ ν
  obtain ⟨hν,hc,h⟩ := A.self_twist_leading b hb hm e he hlt N s hA hs ψ hψ ε hε hred had
    ρ ξ hmodel ϖ hϖ ν hn htw c hl
  exact ⟨hν ▸ ν.isConductor,c,hc,hl,h⟩

end GL3LLC.CubicParameter
