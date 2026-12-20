import GL3LLC.StationaryCubicNormExpansion
import GL3LLC.CubicStationaryAlgebra
import GL3LLC.CubicStationaryArithmetic
import GL3LLC.NonGaloisTraceLattice
import LanglandsFirstMainLemma.Ramification.SymmetricBounds

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryNormTwistQuadratic

open GL3LLC.CubicStationaryAlgebra GL3LLC.CubicStationaryArithmetic
open GL3LLC.NonGaloisTraceLattice GL3LLC.StationaryCubicNormExpansion

/-! The actual norm-twist quadratic linearization. The norm and trace
expansions are proved algebraically, and the discarded terms are killed
by explicit valuation estimates at the additive conductor. -/

/-- Base-field cancellation for the three actual cubic norm coefficients.
The input about the quasi-character is only its quadratic linearization
on the prescribed principal-unit layer. -/
theorem quadratic_character_of_deep_coefficients
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (nu : ContinuousQuasiChar F) (d : ℕ) (c : F)
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (h2 : ord F (2 : F) = 0)
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (u : Fˣ) (A B C : F)
    (hu : (u : F) = 1 + (A + B + C))
    (hA : A ∈ lattice F (((d / 2 + 1 : ℕ) : ℤ)))
    (hB : B ∈ lattice F (((d / 2 + 1 : ℕ) : ℤ)))
    (hC : C ∈ lattice F (((d / 2 + 1 : ℕ) : ℤ))) :
    nu u = psiF.character (c * (A - (A ^ 2 - 2 * B) / 2)) *
      psiF.character (c * C) := by
  let L : ℤ := ((d / 2 + 1 : ℕ) : ℤ)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  have hsum : A + B + C ∈ lattice F L :=
    add_mem_lattice F (add_mem_lattice F hA hB) hC
  have hunit : u ∈ unitFiltration F (d / 3 + 1) := by
    apply (mem_unitFiltration_succ_iff_sub_mem_lattice F (d / 3) u).2
    rw [hu, add_sub_cancel_left]
    exact lattice_antitone F (by dsimp [L]; omega) hsum
  have hlin : nu u = psiF.character (c * ((A + B + C) - (A + B + C) ^ 2 / 2)) := by
    simpa only [hu, add_sub_cancel_left] using hnu u hunit
  have hBC : B + C ∈ lattice F L := add_mem_lattice F hB hC
  have hAB : A * (B + C) ∈ lattice F (L + L) := mul_mem_lattice F hA hBC
  have hsq : (B + C) ^ 2 ∈ lattice F (L + L) := by
    simpa only [pow_two] using mul_mem_lattice F hBC hBC
  have hinv2 : (2 : F)⁻¹ ∈ lattice F 0 := by
    rw [mem_lattice, ord_inv, h2]
    simp
  have hsqdiv : (B + C) ^ 2 / 2 ∈ lattice F (L + L) := by
    simpa only [div_eq_mul_inv, add_zero] using mul_mem_lattice F hsq hinv2
  have herr := add_mem_lattice F hAB hsqdiv
  have hcmem : c ∈ lattice F (-(d : ℤ)) := (mem_lattice F).2 (le_of_eq hc.symm)
  have hcerr := mul_mem_lattice F hcmem herr
  have hcerr1 : c * (A * (B + C) + (B + C) ^ 2 / 2) ∈ lattice F 1 :=
    lattice_antitone F (by dsimp [L]; omega) hcerr
  have htriv : psiF.character (c * (A * (B + C) + (B + C) ^ 2 / 2)) = 1 := by
    apply psiF.isConductor.trivial
    simpa only [hcondF, neg_neg] using hcerr1
  have hlog := quadratic_log_norm_identity A B C h2ne
  have hid : c * ((A + B + C) - (A + B + C) ^ 2 / 2) +
      c * (A * (B + C) + (B + C) ^ 2 / 2) =
      c * (A - (A ^ 2 - 2 * B) / 2) + c * C := by
    linear_combination c * hlog
  have hchar := congrArg psiF.character hid
  rw [ContinuousAddChar.map_add_eq_mul, htriv, mul_one,
    ContinuousAddChar.map_add_eq_mul] at hchar
  exact hlin.trans hchar

section Cubic

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- The full norm-twist identity on a lattice satisfying the manuscript's
two elementary stationary-depth inequalities. No norm expansion, trace
coefficient depth, or target character identity is assumed. -/
theorem norm_twist_quadratic_of_depth
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w d j : ℕ) (hj : 0 < j) (hjd : d < 2 * j)
    (htraceDepth : d / 2 + 1 ≤ (j + w + 2) / 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (htrace : psiE.character = psiF.character.compTrace)
    (nu : ContinuousQuasiChar F) (c : F)
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (u : Eˣ) (hu : (u : E) - 1 ∈ lattice E (j : ℤ)) :
    nu (normUnits F E u) =
      psiE.character (algebraMap F E c * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) *
        psiF.character (c * Algebra.norm F ((u : E) - 1)) := by
  let x : E := (u : E) - 1
  let A : F := Algebra.trace F E x
  let T : F := Algebra.trace F E (x ^ 2)
  let B : F := (A ^ 2 - T) / 2
  let C : F := Algebra.norm F x
  let L : ℤ := ((d / 2 + 1 : ℕ) : ℤ)
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h2])
  have htraceL : ∀ y : E, y ∈ lattice E (j : ℤ) →
      Algebra.trace F E y ∈ lattice F L := by
    intro y hy
    have h := trace_mem_lattice_floor_of_separable_stationary
      F E hres pi hpi w ((w : ℤ) + 2) rfl hderiv hy
    rw [hram] at h
    exact lattice_antitone F (by dsimp [L]; norm_num at h ⊢; omega) h
  have hA : A ∈ lattice F L := htraceL x hu
  have hx2 : x ^ 2 ∈ lattice E (j : ℤ) := by
    have hh := mul_mem_lattice E hu hu
    rw [pow_two]
    exact lattice_antitone E (by omega) hh
  have hT : T ∈ lattice F L := htraceL (x ^ 2) hx2
  have hA2 : A ^ 2 ∈ lattice F L := by
    have hh := mul_mem_lattice F hA hA
    rw [pow_two]
    exact lattice_antitone F (by dsimp [L]; omega) hh
  have hB : B ∈ lattice F L := by
    have hnum := sub_mem_lattice F hA2 hT
    have hinv2 : (2 : F)⁻¹ ∈ lattice F 0 := by
      rw [mem_lattice, ord_inv, h2]
      simp
    simpa only [B, div_eq_mul_inv, add_zero] using mul_mem_lattice F hnum hinv2
  have hC : C ∈ lattice F L := by
    rw [mem_lattice]
    dsimp [C]
    rw [ord_norm, hres, one_nsmul]
    exact (WithTop.coe_le_coe.mpr (by dsimp [L]; omega)).trans hu
  have hnorm : (normUnits F E u : F) = 1 + (A + B + C) := by
    change Algebra.norm F (u : E) = _
    rw [show (u : E) = 1 + x by dsimp [x]; ring]
    simpa only [A, B, C, T, add_assoc] using norm_one_add_cubic F E hdeg h2ne x
  have hbase := quadratic_character_of_deep_coefficients F psiF hcondF nu d c hc h2 hnu
    (normUnits F E u) A B C hnorm hA hB hC
  have htraceQ : A - (A ^ 2 - 2 * B) / 2 = Algebra.trace F E (x - x ^ 2 / 2) := by
    rw [trace_quadratic]
    dsimp [A, B, T]
    field_simp [h2ne]
    ring
  have htraceC : psiE.character (algebraMap F E c * (x - x ^ 2 / 2)) =
      psiF.character (c * Algebra.trace F E (x - x ^ 2 / 2)) := by
    rw [htrace, ContinuousAddChar.compTrace_apply]
    congr 1
    rw [← Algebra.smul_def, map_smul]
    rfl
  rw [htraceQ, ← htraceC] at hbase
  exact hbase

/-- Apply the norm-twist formula to the canonical stationary layer. All
coefficient-depth inequalities follow from the proved stationary arithmetic. -/
theorem norm_twist_quadratic_on_stationary_units
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2 : ℤ) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (htrace : psiE.character = psiF.character.compTrace)
    (nu : ContinuousQuasiChar F) (c : F)
    (hc : ord F c = ((-(d : ℤ) : ℤ) : WithTop ℤ))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (u : Eˣ) (hu : u ∈ unitFiltration E (statDepth m w d)) :
    nu (normUnits F E u) =
      psiE.character (algebraMap F E c * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) *
        psiF.character (c * Algebra.norm F ((u : E) - 1)) := by
  have hb := stationary_basic (d := d) hm hw hmw hprime
  have hjpos : 0 < statDepth m w d := hb.2.1
  have hx : (u : E) - 1 ∈ lattice E (statDepth m w d : ℤ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
    rw [hk] at hu ⊢
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice E k u).1 hu
  exact norm_twist_quadratic_of_depth F E hdeg hram hres hchar w d
    (statDepth m w d) hjpos hb.2.2.2
    (stationary_trace_bound (d := d) hm hw hmw hprime)
    pi hpi hderiv psiF hcondF psiE htrace nu c hc hnu u hx

end Cubic

end GL3LLC.StationaryNormTwistQuadratic
