import GL3LLC.AutomorphicLowNorm
import GL3LLC.IwahoriDeterminantPhase

/-!
# Quadratic norm tests for an automorphic self-twist

For the test element 1 + zβ², the linear and cubic terms of the norm
can contribute at the Swan depth only in the equality case. The square
term is always invisible to the character. At larger Swan depth the
remaining phase would be trivial on the entire residue field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open IwahoriDeterminantPhase CubicResidueData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (b : ℕ) (hb : 0 < b) (hm : m = 4*b)
  (N s : F) (he : A.Depressed N s) (hN : ord F N = ((-(m : ℤ) : ℤ) : WithTop ℤ))
  (hs : s ∈ lattice F (-2 * (b : ℤ)))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d + 1)
  (c : F) (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ)) (hlin : TwistCoefficient F ψ ν c)
  (hphase : ∀ z : F, z ∈ lattice F (3 * (d : ℤ)) →
    ∀ y : A.Eˣ, (y : A.E) = 1 + algebraMap F A.E z * A.β ^ 2 →
      ν.character (normUnits F A.E y) = ψ.character (2 * z * c ^ 3))

/-- Depth of the nonconstant term in the quadratic test element. -/
theorem test_depth (z : F) (hz : z ∈ lattice F (3 * (d : ℤ))) :
    algebraMap F A.E z * A.β ^ 2 ∈ lattice A.E (9 * (d : ℤ) - 2 * (m : ℤ)) := by
  have hz' : algebraMap F A.E z ∈ lattice A.E (9 * (d : ℤ)) := by
    rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
    have h := nsmul_le_nsmul_right ((mem_lattice F).mp hz) 3
    rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h
    refine le_trans (WithTop.coe_le_coe.mpr ?_) h
    norm_num
    omega
  have hβ : A.β ∈ lattice A.E (-(m : ℤ)) := (mem_lattice A.E).mpr A.order.ge
  rw [pow_two]
  exact lattice_antitone A.E (by omega) (mul_mem_lattice A.E hz' (mul_mem_lattice A.E hβ hβ))

include hm hN hs in
private theorem test_terms (hle : b ≤ d) (z : F) (hz : z ∈ lattice F (3 * (d : ℤ))) :
    -2 * s * z + N ^ 2 * z ^ 3 ∈ lattice F (3 * (d : ℤ) - 2 * (b : ℤ)) ∧
    s ^ 2 * z ^ 2 ∈ lattice F (2 * (d : ℤ)) := by
  have h₂ : (-2 : F) ∈ lattice F 0 := by
    apply (mem_lattice_zero_iff F).mpr
    exact neg_mem (show (2 : F) ∈ ringOfIntegers F by exact_mod_cast natCast_mem (ringOfIntegers F) 2)
  have hsz := mul_mem_lattice F hs hz
  have hn : N ∈ lattice F (-(m : ℤ)) := (mem_lattice F).mpr hN.ge
  constructor
  · apply add_mem_lattice
    · rw [mul_assoc]
      exact lattice_antitone F (by omega) (mul_mem_lattice F h₂ hsz)
    · rw [pow_two, pow_succ, pow_two]
      exact lattice_antitone F (by omega) (mul_mem_lattice F (mul_mem_lattice F hn hn)
        (mul_mem_lattice F (mul_mem_lattice F hz hz) hz))
  · rw [← mul_pow, pow_two]
    exact lattice_antitone F (by omega) (mul_mem_lattice F hsz hsz)

include hp hb hm he hN hs hψ hd hc hlin hphase in
/-- Only the linear and cubic terms of the norm contribute to the phase
on the test layer for d ≥ b. -/
theorem test_norm_phase (hle : b ≤ d) (z : F) (hz : z ∈ lattice F (3 * (d : ℤ))) :
    ψ.character (c * (-2 * s * z + N ^ 2 * z ^ 3)) = ψ.character (2 * z * c ^ 3) := by
  let y := principalUnitOf A.E 0 (algebraMap F A.E z * A.β ^ 2)
    (lattice_antitone A.E (by omega) (A.test_depth d z hz))
  have hy : (y : A.E) = 1 + algebraMap F A.E z * A.β ^ 2 := rfl
  obtain ⟨hmain, herr⟩ := test_terms b hm N s hN hs d hle z hz
  have hval : (normUnits F A.E y : F) - 1 =
      (-2 * s * z + N ^ 2 * z ^ 3) + s ^ 2 * z ^ 2 := by
    rw [coe_normUnits, norm_apply, hy, A.depressed_norm_quadratic hp N s he]
    ring
  have hu : normUnits F A.E y ∈ unitFiltration F ((ν.conductor - 1) / 2 + 1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hval]
    exact add_mem_lattice F (lattice_antitone F (by omega) hmain)
      (lattice_antitone F (by omega) herr)
  have hc' : c ∈ lattice F (-(d : ℤ)) := (mem_lattice F).mpr hc.ge
  have htriv : ψ.character (c * (s ^ 2 * z ^ 2)) = 1 :=
    (ψ.isConductor.trivialOnLattice_iff.mpr (by omega)) _ (mul_mem_lattice F hc' herr)
  have h := hphase z hz y hy
  rwa [hlin.2 _ hu, hval, mul_add, ContinuousAddChar.map_add_eq_mul, htriv, mul_one] at h

include hp hb hm he hN hs hψ hchar hd hc hlin hphase in
/-- The quadratic test excludes d > b and supplies the residue pairing
used in the leading root equation at d = b. -/
theorem test_norm :
    d ≤ b ∧ (d = b → ∀ z : F, z ∈ lattice F ((3*b : ℕ) : ℤ) →
      ψ.character (c * (-2 * s * z + N ^ 2 * z ^ 3)) = ψ.character (2 * z * c ^ 3)) := by
  have h := A.test_norm_phase hp b hb hm N s he hN hs ψ hψ ν d hd c hc hlin hphase
  constructor
  · by_contra! hgt
    obtain ⟨x, hx, hne⟩ := ψ.isConductor.exists_ord_eq_predecessor
    have h₂ : ord F (2 : F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num) (by rw [hchar]; norm_num)
    have ht : ord F (2 * c ^ 3) = ((-3 * (d : ℤ) : ℤ) : WithTop ℤ) := by
      rw [ord_mul, h₂, zero_add, ord_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul,
        WithTop.coe_eq_coe]
      norm_num
    have ht0 : 2 * c ^ 3 ≠ 0 := (ord_ne_top_iff F).mp (by rw [ht]; exact WithTop.coe_ne_top)
    let z := x / (2 * c ^ 3)
    have hz : z ∈ lattice F (3 * (d : ℤ)) := by
      dsimp only [z]
      rw [div_mem_lattice_iff F _ _ _ _ ht, mem_lattice, hx,
        WithTop.coe_le_coe]
      omega
    have heq : 2 * z * c ^ 3 = x := by
      rw [mul_comm (2 : F) z, mul_assoc]
      exact div_mul_cancel₀ _ ht0
    have hc' : c ∈ lattice F (-(d : ℤ)) := (mem_lattice F).mpr hc.ge
    have hmain := (test_terms b hm N s hN hs d hgt.le z hz).1
    apply hne
    rw [← heq, ← h hgt.le z hz]
    exact (ψ.isConductor.trivialOnLattice_iff.mpr (by omega)) _ (mul_mem_lattice F hc' hmain)
  · rintro rfl z hz
    exact h le_rfl z (by simpa using hz)

end GL3LLC.CubicParameter
