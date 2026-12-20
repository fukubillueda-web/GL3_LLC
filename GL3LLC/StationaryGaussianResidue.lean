import GL3LLC.StationaryGaussianNormalization

/-!
# The actual leading residue in the stationary Gaussian

Leading-layer character normalization extends from Teichmuller lifts to
every integral element. Applied to the actual leading unit `x*pi^S`, it
identifies every Gaussian summand with its residue-field quadratic phase.
-/

namespace GL3LLC.StationaryGaussianResidue

open LanglandsFirstMainLemma
open scoped BigOperators

noncomputable section

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Leading-layer normalization on the Teichmuller section determines the
character on every integral lift of the same residue. -/
theorem integral_leading_layer_evaluation
    (psi : LocalAddCharData E) (w : ℕ)
    (hpsi : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : FiniteAddChar (ResidueField E)) (D0 : ResidueField E)
    (hlead : ∀ z : ResidueField E,
      (psi.character ((teichmuller E z : E) * (pi : E) ^ (-(w : ℤ))) : ℂ) =
        Psi (D0 * z))
    (a : ringOfIntegers E) :
    (psi.character ((a : E) * (pi : E) ^ (-(w : ℤ))) : ℂ) =
      Psi (D0 * residueMap E a) := by
  have hdiff : (a : E) - (teichmuller E (residueMap E a) : E) ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E a (teichmuller E (residueMap E a))).1
    simp
  have hpow : (pi : E) ^ (-(w : ℤ)) ∈ lattice E (-(w : ℤ)) := by
    rw [mem_lattice, ord_zpow, ord_uniformizer E hpi]
    simp
  have htriv : psi.character
      (((a : E) - (teichmuller E (residueMap E a) : E)) *
        (pi : E) ^ (-(w : ℤ))) = 1 := by
    apply psi.isConductor.trivial
    apply lattice_antitone E (show -psi.conductor ≤ 1 + -(w : ℤ) by rw [hpsi]; omega)
    exact mul_mem_lattice E hdiff hpow
  have hid : (a : E) * (pi : E) ^ (-(w : ℤ)) =
      (teichmuller E (residueMap E a) : E) * (pi : E) ^ (-(w : ℤ)) +
        ((a : E) - (teichmuller E (residueMap E a) : E)) *
          (pi : E) ^ (-(w : ℤ)) := by ring
  rw [hid, ContinuousAddChar.map_add_eq_mul, htriv, mul_one, hlead]

/-- The actual integral leading coefficient gives the residue-field value
of each quadratic summand; no phase or sum equality is assumed. -/
theorem quadratic_term_eq_residue
    (psi : LocalAddCharData E) (w S : ℕ) (hSw : w ≤ S)
    (hpsi : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (h2 : ord E (2 : E) = 0) (hchar : ringChar (ResidueField E) ≠ 2)
    (Psi : FiniteAddChar (ResidueField E)) (D0 : ResidueField E)
    (hlead : ∀ z : ResidueField E,
      (psi.character ((teichmuller E z : E) * (pi : E) ^ (-(w : ℤ))) : ℂ) =
        Psi (D0 * z))
    (x : E) (a : ringOfIntegers E) (ha : (a : E) = x * (pi : E) ^ S)
    (z : ResidueField E) :
    (psi.character (x * (pi : E) ^ (S - w) * (teichmuller E z : E) ^ 2 / 2) : ℂ) =
      Psi (D0 * residueMap E a * z ^ 2 / 2) := by
  have h2ne : (2 : E) ≠ 0 := (ord_ne_top_iff E).1 (by rw [h2]; simp)
  have h2K : (2 : ResidueField E) ≠ 0 := Ring.two_ne_zero hchar
  have hpi0 : (pi : E) ≠ 0 := (ord_ne_top_iff E).1 (by rw [ord_uniformizer E hpi]; simp)
  let half : ringOfIntegers E := ⟨(2 : E)⁻¹, (mem_lattice_zero_iff E).1 (by
    rw [mem_lattice, ord_inv, h2]
    simp)⟩
  have hhalf : (2 : ringOfIntegers E) * half = 1 := by
    apply Subtype.ext
    change (2 : E) * (2 : E)⁻¹ = 1
    exact mul_inv_cancel₀ h2ne
  have hresHalf : residueMap E half = (2 : ResidueField E)⁻¹ := by
    have hm : (2 : ResidueField E) * residueMap E half = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (residueMap E) hhalf
    apply mul_left_cancel₀ h2K
    rw [hm, mul_inv_cancel₀ h2K]
  let t : ringOfIntegers E := a * (teichmuller E z) ^ 2 * half
  have hpow : (pi : E) ^ S * (pi : E) ^ (-(w : ℤ)) = (pi : E) ^ (S - w) := by
    rw [← zpow_natCast, ← zpow_add₀ hpi0, ← zpow_natCast]
    congr 1
    omega
  have harg : x * (pi : E) ^ (S - w) * (teichmuller E z : E) ^ 2 / 2 =
      (t : E) * (pi : E) ^ (-(w : ℤ)) := by
    dsimp [t, half]
    rw [ha, ← hpow]
    ring
  rw [harg, integral_leading_layer_evaluation E psi w hpsi pi hpi Psi D0 hlead t]
  congr 1
  simp only [t, map_mul, map_pow, residueMap_teichmuller, hresHalf]
  ring

/-- Construct the leading integral unit and its nonzero residue, and
express the actual even stationary Gaussian using that residue. -/
theorem exists_stationaryGaussian_residue
    (psi : LocalAddCharData E) (w S : ℕ) (hSw : w ≤ S)
    (heven : Even (S - w)) (hpsi : psi.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (h2 : ord E (2 : E) = 0) (hchar : ringChar (ResidueField E) ≠ 2)
    (Psi : FiniteAddChar (ResidueField E)) (D0 : ResidueField E)
    (hlead : ∀ z : ResidueField E,
      (psi.character ((teichmuller E z : E) * (pi : E) ^ (-(w : ℤ))) : ℂ) =
        Psi (D0 * z))
    (x : E) (hx : ord E x = ((-(S : ℤ) : ℤ) : WithTop ℤ)) :
    letI := residueFieldFintype E
    ∃ a : ringOfIntegers E,
      (a : E) = x * (pi : E) ^ S ∧
      ord E (a : E) = 0 ∧ residueMap E a ≠ 0 ∧
      (∀ z : ResidueField E,
        (psi.character (x * (pi : E) ^ (S - w) * (teichmuller E z : E) ^ 2 / 2) : ℂ) =
          Psi (D0 * residueMap E a * z ^ 2 / 2)) ∧
      StationaryGaussianFactor.stationaryGaussian E psi pi (S - w) x =
        (Real.sqrt (residueCard E : ℝ) : ℂ)⁻¹ *
          ∑ z : ResidueField E, Psi ((D0 * residueMap E a / 2) * z ^ 2) := by
  letI := residueFieldFintype E
  have hord : ord E (x * (pi : E) ^ S) = 0 := by
    rw [ord_mul, hx, ord_pow, ord_uniformizer E hpi]
    change ((-(S : ℤ) : ℤ) : WithTop ℤ) + S • ((1 : ℤ) : WithTop ℤ) = 0
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
    norm_num [nsmul_eq_mul]
  let a : ringOfIntegers E := ⟨x * (pi : E) ^ S, (mem_lattice_zero_iff E).1 (by
    rw [mem_lattice, hord]
    simp)⟩
  have ha0 : residueMap E a ≠ 0 := by
    intro hz
    have hmem := (residueMap_eq_zero_iff E a).1 hz
    change x * (pi : E) ^ S ∈ lattice E 1 at hmem
    rw [mem_lattice, hord] at hmem
    change ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) at hmem
    have := WithTop.coe_le_coe.mp hmem
    omega
  have hterm := quadratic_term_eq_residue E psi w S hSw hpsi pi hpi h2 hchar
    Psi D0 hlead x a rfl
  refine ⟨a, rfl, hord, ha0, hterm, ?_⟩
  rw [StationaryGaussianNormalization.stationaryGaussian_eq_normalized_even
    E psi w S hSw heven hpsi hchar h2 x pi hx hpi]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [hterm z]
  congr 1
  ring

end
end GL3LLC.StationaryGaussianResidue
