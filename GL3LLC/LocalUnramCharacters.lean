import GL3LLC.LocalPair
import GL3LLC.FiniteGaussNorm

/-!
# Conductors, finite normalization and additive scaling in unramified degree three
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

open RankThree LocalWeil ArtinTraceCharacter EpsilonPower
open scoped Classical

noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

abbrev data (ξ : Reg F L) := canonicalLocalQuasiCharData L ξ.val

def twisted (ξ : Reg F L) (ν : ContinuousQuasiChar F) : Reg F L :=
  ⟨ξ.val * ν.compNorm, (regular_mul_compNorm_iff F L ξ.val ν).mpr ξ.property⟩

theorem twisted_mul (ξ : Reg F L) (ν μ : ContinuousQuasiChar F) :
    twisted F L (twisted F L ξ ν) μ = twisted F L ξ (ν * μ) := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro u
  simp only [twisted, ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.compNorm_apply,
    mul_assoc]

def Minimal (θ : Reg F L) : Prop :=
  ∀ ν, (data F L θ).conductor ≤ (data F L (twisted F L θ ν)).conductor

/-- Choose the least conductor on the actual norm-twist orbit. -/
theorem exists_minimal (ξ : Reg F L) :
    ∃ θ : Reg F L, Minimal F L θ ∧ ∃ μ, ξ = twisted F L θ μ := by
  have hx : ∃ n : ℕ, ∃ ν, (data F L (twisted F L ξ ν)).conductor = n :=
    ⟨_, 1, rfl⟩
  obtain ⟨ν,hν⟩ := Nat.find_spec hx
  refine ⟨twisted F L ξ ν, ?_, ν⁻¹, ?_⟩
  · intro μ
    rw [hν, twisted_mul]
    exact Nat.find_min' hx ⟨_, rfl⟩
  · rw [twisted_mul, mul_inv_cancel]
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro u
    change ξ.val u = ξ.val u * (1:ℂˣ)
    rw [mul_one]

/-- Norm pullback preserves the exact conductor. At equal conductors
possible cancellation is ruled out by minimality itself. -/
theorem conductor_max (he : ramificationIndex F L = 1)
    (θ : Reg F L) (hθ : Minimal F L θ) (ν : ContinuousQuasiChar F) :
    (data F L (twisted F L θ ν)).conductor =
      max (data F L θ).conductor (canonicalLocalQuasiCharData F ν).conductor := by
  have hν := (unramified_multiplicativeConductor_compNorm F L he ν
    (canonicalLocalQuasiCharData F ν).conductor).mpr (canonicalLocalQuasiCharData F ν).isConductor
  have hc := (data F L (twisted F L θ ν)).isConductor
  by_cases h : (data F L θ).conductor < (canonicalLocalQuasiCharData F ν).conductor
  · rw [max_eq_right h.le]
    exact hc.unique ((data F L θ).isConductor.mul_of_lt hν h)
  · apply le_antisymm ((data F L θ).isConductor.mul_conductor_le_max hν hc)
    rw [max_eq_left (le_of_not_gt h)]
    exact hθ ν

theorem trace_conductor (he : ramificationIndex F L = 1) (ψ : LocalAddCharData F) :
    (traceAddCharData F L ψ).conductor = ψ.conductor :=
  (traceAddCharData F L ψ).isConductor.unique
    ((unramified_additiveConductor_compTrace F L he ψ.character ψ.conductor).mpr ψ.isConductor)

abbrev baseUnit (x : Fˣ) := Units.map (algebraMap F L).toMonoidHom x

def denominator (he : ramificationIndex F L = 1) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (χ : LocalQuasiCharData L) (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0) :
    AdmissibleGamma L χ (traceAddCharData F L ψ) :=
  ⟨(baseUnit F L π)^χ.conductor, by
    rw [Units.val_pow_eq_pow_val, ord_pow, trace_conductor F L he, hψ]
    change χ.conductor • ord L (algebraMap F L (π : F)) = _
    rw [ord_algebraMap, he, one_nsmul, hπ]
    simp⟩

theorem scalar_twisted (hdeg : Module.finrank F L = 3) (ξ : Reg F L)
    (ω ν : ContinuousQuasiChar F)
    (hω : ∀ t, ω t = ξ.val (baseUnit F L t)) (t : Fˣ) :
    (ω * ν ^ 3) t = (twisted F L ξ ν).val (baseUnit F L t) := by
  have hnorm : Units.map (Algebra.norm F) (baseUnit F L t) = t^3 := by
    apply Units.ext
    change Algebra.norm F (algebraMap F L (t : F)) = ↑(t^3)
    rw [Algebra.norm_algebraMap, hdeg, Units.val_pow_eq_pow_val]
  simp only [twisted, ContinuousQuasiChar.mul_apply, ContinuousQuasiChar.pow_apply,
    ContinuousQuasiChar.compNorm_apply, hnorm, map_pow, hω]

/-- The product of matrix volume, determinant power and transverse
multiplicity gives exactly the normalization by the rank-one norm. -/
theorem normalize_gauss (q M : ℕ) (hq : 0 < q) (s z : ℂ) (hz : z ≠ 0)
    (hn : ‖z‖^2 = (q:ℝ)^(3*M)) :
    (q:ℂ)^(3*(M:ℂ)*(2-s)) * ((q:ℂ)^(9*M))⁻¹ * ((q:ℂ)^(3*M) * z) =
      phase z * (q:ℂ)^(3*(M:ℂ)*(1/2-s)) := by
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hnorm : (↑‖z‖:ℂ) = (q:ℂ)^(((3*M:ℕ):ℂ)*(1/2)) := by
    rw [← Real.sqrt_sq (norm_nonneg z), hn, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.natCast_cpow_natCast_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [phase_of_ne_zero hz, hnorm, div_eq_mul_inv]
  calc
    _ = ((q:ℂ)^(3*(M:ℂ)*(2-s)) * ((q:ℂ)^(9*M))⁻¹ * (q:ℂ)^(3*M)) * z := by ring
    _ = (((q:ℂ)^(((3*M:ℕ):ℂ)*(1/2)))⁻¹ * (q:ℂ)^(3*(M:ℂ)*(1/2-s))) * z := by
      congr 1
      rw [← Complex.cpow_natCast, ← Complex.cpow_natCast, ← Complex.cpow_neg,
        ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq', ← Complex.cpow_add _ _ hq',
        ← Complex.cpow_add _ _ hq']
      congr 1
      push_cast
      ring
    _ = _ := by ring

omit [Module.Finite F L] [IsGalois F L] in
theorem norm_gauss (hres : residueDegree F L = 3) (χ : LocalQuasiCharData L)
    (ψ : LocalAddCharData L) (Γ : AdmissibleGamma L χ ψ) (hχ : 0 < χ.conductor) :
    ‖finiteGaussSum χ ψ Γ‖^2 = (residueCard F:ℝ)^(3 * χ.conductor) := by
  have hc : residueCard L = residueCard F ^ 3 := by
    have h : Nat.card (ResidueField L) = Nat.card (ResidueField F) ^ residueDegree F L := by
      rw [residueDegree_eq_finrank_residueField]
      exact Module.natCard_eq_pow_finrank
    letI := residueFieldFintype L
    letI := residueFieldFintype F
    rw [hres] at h
    rwa [residueCard, residueCard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [Fourier.finiteGaussSum_norm_sq L χ ψ Γ hχ, hc, Nat.cast_pow, pow_mul]

private theorem trace_scale (ψ : LocalAddCharData F) (u : Fˣ) :
    traceAddCharData F L (scaleAddCharData F ψ u) =
      scaleAddCharData L (traceAddCharData F L ψ) (baseUnit F L u) := by
  suffices h : (traceAddCharData F L (scaleAddCharData F ψ u)).character =
      (scaleAddCharData L (traceAddCharData F L ψ) (baseUnit F L u)).character by
    generalize traceAddCharData F L (scaleAddCharData F ψ u) = φ at h ⊢
    generalize scaleAddCharData L (traceAddCharData F L ψ) (baseUnit F L u) = φ' at h ⊢
    cases φ with
    | mk f a hf =>
      cases φ' with
      | mk g b hg =>
        change f = g at h
        subst g
        cases hf.unique hg
        rfl
  apply ContinuousAddChar.ext
  intro x
  rw [traceAddCharData_apply, scaleAddCharData_character_apply,
    scaleAddCharData_character_apply, traceAddCharData_apply]
  rw [show (baseUnit F L u:L) * x = (u:F) • x by rw [Algebra.smul_def]; rfl,
    map_smul, smul_eq_mul]

/-- Rank-one change of additive character, written in the base cardinality. -/
theorem line_scale (he : ramificationIndex F L = 1) (hres : residueDegree F L = 3)
    (χ : LocalQuasiCharData L) (ψ : LocalAddCharData F) (u : Fˣ)
    (Γ : AdmissibleGamma L χ (traceAddCharData F L ψ))
    (Γ' : AdmissibleGamma L χ (traceAddCharData F L (scaleAddCharData F ψ u))) (s : ℂ) :
    lineEpsilon L χ (traceAddCharData F L (scaleAddCharData F ψ u)) Γ' s =
      (χ.character (baseUnit F L u):ℂ) * lineEpsilon L χ (traceAddCharData F L ψ) Γ s *
      power F (3 * unitOrder F u) s := by
  have horder : unitOrder L (baseUnit F L u) = unitOrder F u := by
    apply WithTop.coe_injective (α := ℤ)
    rw [← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder]
    change ord L (algebraMap F L (u:F)) = _
    rw [ord_algebraMap, he, one_nsmul]
  have hq : (residueCard F:ℂ) ≠ 0 := by
    letI := residueFieldFintype F
    exact_mod_cast (Fintype.card_pos (α := ResidueField F)).ne'
  generalize ht : traceAddCharData F L (scaleAddCharData F ψ u) = φ at Γ' ⊢
  have hf := ht.symm.trans (trace_scale F L ψ u)
  clear ht
  subst φ
  rw [lineEpsilon, lineEpsilon, power_residueDegree F L, power_residueDegree F L, hres,
    delta_additive_scale L χ _ (baseUnit F L u) Γ Γ', scaleAddCharData_conductor, horder,
    ← add_assoc, mul_add, power, Int.cast_add, add_mul, Complex.cpow_add _ _ hq]
  simp only [power, Int.cast_mul, Int.cast_ofNat, mul_assoc]
  ring

end
end GL3LLC.LocalUnram
