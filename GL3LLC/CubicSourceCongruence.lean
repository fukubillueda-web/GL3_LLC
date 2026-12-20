import GL3LLC.BoundaryLinear
import GL3LLC.ClassicalRefinement

/-!
# The primary part of the local constant comparison

The inverse refined Swan representative is the norm of the shifted
generator. The only remaining factors in the quotient are primary by
the principal-unit congruence and the additive phase. This proves
prop:cubic-source-congruence for the actual twist, without a choice
of compatible roots of determinants.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

def ThreePrimary (z : ℂ) : Prop := ∃ k : ℕ, z ^ (3^k : ℕ) = 1

namespace ThreePrimary

variable {z w : ℂ}

private theorem promote (h : ThreePrimary z) (h' : ThreePrimary w) :
    ∃ k : ℕ, z ^ (3^k : ℕ) = 1 ∧ w ^ (3^k : ℕ) = 1 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ⟨i+j, by rw [pow_add, pow_mul, hi, one_pow],
    by rw [add_comm, pow_add, pow_mul, hj, one_pow]⟩

theorem mul (h : ThreePrimary z) (h' : ThreePrimary w) : ThreePrimary (z*w) := by
  obtain ⟨k,hz,hw⟩ := promote h h'
  exact ⟨k, by rw [mul_pow, hz, hw, mul_one]⟩

theorem div (h : ThreePrimary z) (h' : ThreePrimary w) : ThreePrimary (z/w) := by
  obtain ⟨k,hz,hw⟩ := promote h h'
  exact ⟨k, by rw [div_pow, hz, hw, div_one]⟩

theorem of_cube (h : ThreePrimary (z^3)) : ThreePrimary z := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1, by rw [pow_succ', pow_mul, hi]⟩

theorem descend {n : ℕ} (hn : ¬ 3 ∣ n) (hp : ThreePrimary (z/w))
    (hz : z ≠ 0) (h : (z ^ 4) ^ n = (w ^ 4) ^ n) : z = w := by
  obtain ⟨k,hk⟩ := hp
  have hcop : (3^k).Coprime (4*n) :=
    ((by decide : Nat.Coprime 3 4).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr hn)).pow_left _
  have hpw : (z/w) ^ (4*n) = 1 := by
    rw [pow_mul, div_pow, div_pow, ← h, div_self (pow_ne_zero _ (pow_ne_zero _ hz))]
  have hw : w ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide), zero_pow (by intro e; simp [e] at hn)] at h
    exact pow_ne_zero _ (pow_ne_zero _ hz) h
  exact (div_eq_one_iff_eq hw).mp ((pow_eq_one_iff_of_coprime hcop).mp ⟨hk,hpw⟩)

private theorem scalar (a b c t : ℂˣ) (r g : ℂ)
    (hg : g^4 = 1) (hr : r^3 = (↑(b*c^3) : ℂ)⁻¹)
    (hp : ThreePrimary (z / (r * (g⁻¹)^3)))
    (ha : ThreePrimary ((↑(a^3/b) : ℂ))) (ht : ThreePrimary (t:ℂ)) :
    ThreePrimary (z / ((a:ℂ)⁻¹ * (c:ℂ)⁻¹ * (t:ℂ) * g)) := by
  have hgn : g ≠ 0 := by intro h; simp [h] at hg
  have hgi : (g⁻¹)^3 = g := by
    rw [inv_pow, eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero 3 hgn), ← pow_succ', hg]
  have hrn : r ≠ 0 := by intro h; simp [h] at hr
  have hm : ThreePrimary (r * (a:ℂ) * (c:ℂ)) := by
    apply of_cube
    rw [mul_pow, mul_pow, hr, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at ha
    convert ha using 1
    field_simp
  rw [hgi] at hp
  convert (hp.mul hm).div ht using 1
  field_simp

end ThreePrimary

namespace CubicParameter

open MonomialInduction CubicInductionConstant LocalWeil CubicStationaryArithmetic
open CubicSourceGaussian StationaryGaussianFactor StationaryGaussianNormalization
open GodementJacquet

variable {F M : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup M] [Module ℂ M] {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (R : FDRep ℂ (W F))
  (hs : smooth F R) (hi : LocalWeil.Irreducible F R)
  (hw : irreducibleOnWildInertia F R) (hd : Module.finrank ℂ R = 3)

include hψ hs hi hw hd in
set_option maxHeartbeats 1200000 in
theorem primary_ratio (hp : ¬ 3 ∣ m)
    (ρ : Representation ℂ (Group3 F) M) (ξ : ContinuousQuasiChar A.E)
    (hmodel : A.Model ψ ρ ξ)
    (hdet : ∀ g, determinantCharacter R g = ξ (A.scalarUnits (recMap F g)))
    (ν : LocalQuasiCharData F) (c : F) (hc : CubicWeil.Linearizes F ψ ν c)
    (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E c)
    (ho : ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ))
    (hclass : InverseClass F (MonomialInduction.twist R (lift F ν.character)) ψ
      (normUnits F A.E x)) :
    ThreePrimary (LocalWeil.epsilon F (MonomialInduction.twist R (lift F ν.character))
      ψ (1/2) / GodementJacquet.epsilon F (GodementJacquet.twist F ρ ν.character) ψ (1/2)) := by
  letI := residueFieldFintype F
  let a := normUnits F A.E x
  let π := integralNorm F A.E A.pi
  let r := S m (ν.conductor-1)
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  have hπ : (ValuativeRel.valuation F).IsUniformizer (π:F) := by
    rw [show (π:F) = _ from coe_integralNorm F A.E A.pi]
    exact CubicNormResidue.norm_uniformizer F A.E A.res _ A.uniformizer
  have ha := CubicSourceGaussian.norm_order F A.E A.res r x ho
  obtain ⟨t,ht⟩ := (reciprocity F).1 a
  obtain ⟨w,hw₁,k,hk⟩ := ClassicalRefinement.congruence F hchar _
    (smooth_twist F R ν.character hs) (CubicWeil.irreducible_twist F R _ hi)
    (irreducible_wild_twist F R hw _) hd ψ hψ a hclass r ha π hπ t ht
  rw [determinantCharacter_twist, MonoidHom.mul_apply, MonoidHom.pow_apply, hd,
    lift_apply, hdet, ht] at hw₁
  rw [LocalWeil.epsilon_half, A.conceptual_factor ψ hψ hp ρ ξ hmodel ν c hc x hx ho]
  refine ThreePrimary.scalar _ (ξ (A.scalarUnits a)) _ _ w _
    (factor_fourth F A.E A.degree A.res A.pi A.uniformizer ψ hψ r x ho) hw₁ ?_ ?_ ?_
  · rw [← stationary_norm]
    refine ⟨k, ?_⟩
    rcases Nat.even_or_odd r with he | ho'
    · have h₂ : ord F (2:F) = 0 :=
        ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
          (by rw [hchar]; norm_num)
      have hg := stationaryGaussian_eq_normalized_even F ψ 0 r (Nat.zero_le _)
        (by simpa using he) (by simpa using hψ)
        (CubicDiscriminantCharacter.residue_char_ne_two F hchar) h₂ _ π ha hπ
      rw [Nat.sub_zero] at hg
      rw [if_pos he] at hk
      rw [hg]
      exact hk
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho')] at hk
      rw [stationaryGaussian_of_odd F ψ π ho']
      exact hk
  · obtain ⟨j,hj⟩ := CubicSourceUnits.quasiChar_pow F A.E A.degree A.res hchar x ξ
    rw [map_div, map_pow] at hj
    exact ⟨j, by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hj⟩
  · obtain ⟨j,hj⟩ := CubicSourceUnits.addChar_pow F hchar ψ (Algebra.trace F A.E (x:A.E))
    exact ⟨j, by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hj⟩

end CubicParameter
end GL3LLC
