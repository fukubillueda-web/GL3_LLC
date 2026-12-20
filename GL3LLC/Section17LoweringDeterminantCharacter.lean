import GL3LLC.Section17IwahoriTrace
import GL3LLC.Section17LoweringUnitLayer
import GL3LLC.Section17DeterminantDepth

/-!
# The conductor-lowering determinant character on actual matrices

This combines the constructed principal-unit character with the proved
three-by-three determinant expansion. It proves the equation in
`lem:automorphic-conductor-lowering` for all matrices with entries of depth
`a`, including `pi^a` times every integral Iwahori-order matrix.
Neither character extension nor determinant coefficient bounds are inputs.
-/

namespace GL3LLC.Section17LoweringDeterminantCharacter

open LanglandsFirstMainLemma
open GL3LLC.Section17LoweringUnitLayer GL3LLC.Section17DeterminantDepth

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem det_one_add_sub_one_mem {a : ℕ} (ha : 0 < a)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : HasEntryDepth F (a : ℤ) X) :
    Matrix.det (1 + X) - 1 ∈ lattice F (a : ℤ) := by
  have herr := nonlinear_error_mem_succ F (by omega : 1 ≤ (a : ℤ)) hX
  have hsum := add_mem_lattice F (trace_mem F hX)
    (lattice_antitone F (by omega : (a : ℤ) ≤ (a : ℤ) + 1) herr)
  convert hsum using 1
  ring

theorem det_one_add_ne_zero {a : ℕ} (ha : 0 < a)
    {X : Matrix (Fin 3) (Fin 3) F} (hX : HasEntryDepth F (a : ℤ) X) :
    Matrix.det (1 + X) ≠ 0 := by
  have hc := det_one_add_sub_one_mem F ha hX
  intro hz
  rw [hz, zero_sub, mem_lattice, ord_neg, ord_one] at hc
  have hn : (a : ℤ) ≤ 0 := by exact_mod_cast hc
  omega

/-- The determinant is an actual field unit, with nonvanishing proved. -/
def detOneAddUnit {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) : Fˣ :=
  Units.mk0 (Matrix.det (1 + X)) (det_one_add_ne_zero F ha hX)

@[simp] theorem coe_detOneAddUnit {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    (detOneAddUnit F ha X hX : F) = Matrix.det (1 + X) := rfl

theorem detOneAddUnit_mem {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    detOneAddUnit F ha X hX ∈ unitFiltration F a := by
  cases a with
  | zero => omega
  | succ n =>
      apply (mem_unitFiltration_succ_iff_sub_mem_lattice F n _).2
      exact det_one_add_sub_one_mem F ha hX

/-- The quadratic and cubic determinant terms disappear under the
constructed character because they lie in the next principal-unit layer. -/
theorem determinant_character_eq_trace
    {a : ℕ} (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (χ : ContinuousQuasiChar F)
    (hχ : ∀ u : Fˣ, u ∈ unitFiltration F a →
      χ u = ψ (b * ((u : F) - 1)))
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    χ (detOneAddUnit F ha X hX) = ψ (b * Matrix.trace X) := by
  rw [hχ _ (detOneAddUnit_mem F ha X hX), coe_detOneAddUnit]
  have herr := scaled_next_lattice_trivial ψ hψ hb
    (nonlinear_error_mem_succ F (by omega : 1 ≤ (a : ℤ)) hX)
  rw [show b * (Matrix.det (1 + X) - 1) =
    b * Matrix.trace X + b * (Matrix.det (1 + X) - 1 - Matrix.trace X) by ring]
  rw [ContinuousAddChar.map_add_eq_mul, herr, mul_one]

/-- The exact character used in the manuscript exists and satisfies the
determinant identity simultaneously for every matrix in depth `a`. -/
theorem exists_lowering_character_for_matrices
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ)) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (a + 1) ∧
      ∀ (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X),
        χ (detOneAddUnit F ha X hX) = ψ (b * Matrix.trace X) := by
  obtain ⟨χ, hcond, hχ⟩ := exists_lowering_character a ha ψ hψ b hb
  exact ⟨χ, hcond, fun X hX =>
    determinant_character_eq_trace F ha ψ hψ b hb χ hχ X hX⟩

/-- Application to the manuscript's `pi^a` times integral order matrices. -/
theorem exists_lowering_character_for_integral_matrices
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (pi : F) (hpi : ord F pi = 1) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (a + 1) ∧
      ∀ A : Matrix (Fin 3) (Fin 3) (ringOfIntegers F),
        χ (detOneAddUnit F ha (pi ^ a • A.map (fun x => (x : F)))
          (uniformizer_pow_smul_hasEntryDepth F pi hpi a A)) =
            ψ (b * Matrix.trace (pi ^ a • A.map (fun x => (x : F)))) := by
  obtain ⟨χ, hcond, hχ⟩ := exists_lowering_character_for_matrices F a ha ψ hψ b hb
  exact ⟨χ, hcond, fun A => hχ _
    (uniformizer_pow_smul_hasEntryDepth F pi hpi a A)⟩


/-- For the actual scaled Iwahori order, the constructed determinant
character cancels the original parameter phase. The scalar approximation is
proved from the radical condition; it is not an extra character identity. -/
theorem exists_lowering_character_for_iwahori
    (a : ℕ) (ha : 0 < a)
    (ψ : ContinuousAddChar F) (hψ : IsAdditiveConductor F ψ (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (pi : F) (hpi : ord F pi = 1)
    (beta : Matrix (Fin 3) (Fin 3) F)
    (hbeta : Section17IwahoriTrace.IsIwahoriRadical F (pi ^ a • (beta - b • 1))) :
    ∃ χ : ContinuousQuasiChar F,
      IsMultiplicativeConductor F χ (a + 1) ∧
      ∀ (Y : Matrix (Fin 3) (Fin 3) F)
        (hY : Section17IwahoriTrace.IsIntegralIwahori F Y),
        χ (detOneAddUnit F ha (pi ^ a • Y)
          (Section17IwahoriTrace.uniformizer_pow_smul_hasEntryDepth F a pi hpi hY)) =
            ψ (Matrix.trace (beta * (pi ^ a • Y))) := by
  obtain ⟨χ, hcond, hχ⟩ := exists_lowering_character_for_matrices F a ha ψ hψ b hb
  refine ⟨χ, hcond, ?_⟩
  intro Y hY
  exact (hχ (pi ^ a • Y)
    (Section17IwahoriTrace.uniformizer_pow_smul_hasEntryDepth F a pi hpi hY)).trans
      (Section17IwahoriTrace.character_scalar_approximation F ψ hψ a pi b beta Y
        hY hbeta).symm

end

end GL3LLC.Section17LoweringDeterminantCharacter
