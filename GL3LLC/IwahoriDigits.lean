import GL3LLC.IwahoriUnits
import GL3LLC.CubicIwahoriBasis

/-!
# Diagonal representatives for consecutive Iwahori layers

The three diagonal residues determine a matrix modulo the radical. Left
multiplication transports these representatives to any layer when the
multiplier and its inverse have opposite depths. The adapted cubic basis
supplies such multipliers at the field valuation of every nonzero element.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.IwahoriDigits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Diagonal Teichmüller lifts of a residue triple. -/
noncomputable def diag (x : Fin 3 → ResidueField F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.diagonal (fun i => (teichmuller F (x i) : F))

theorem diag_mem (x : Fin 3 → ResidueField F) : InIwahoriPower F 0 (diag F x) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [diag, Matrix.diagonal_apply_eq, entryDepth_zero, lt_self_iff_false, if_false]
    exact (mem_lattice_zero_iff F).mpr (teichmuller F (x i)).property
  · simp [diag, Matrix.diagonal_apply_ne _ hij]

theorem exists_unique_digit (X : Matrix (Fin 3) (Fin 3) F) (hX : InIwahoriPower F 0 X) :
    ∃! x, InIwahoriPower F 1 (X - diag F x) := by
  let a (i : Fin 3) : ringOfIntegers F :=
    ⟨X i i, (mem_lattice_zero_iff F).mp (by simpa [entryDepth_zero] using hX i i)⟩
  refine ⟨fun i => residueMap F (a i), ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, diag, Matrix.diagonal_apply_eq, entryDepth_one,
        le_refl, if_true]
      exact (residueMap_eq_residueMap_iff F (a i) (teichmuller F (residueMap F (a i)))).mp
        (residueMap_teichmuller F _).symm
    · have hd : entryDepth 1 i j = entryDepth 0 i j := by
        simp only [entryDepth_one, entryDepth_zero, le_iff_lt_or_eq, or_iff_left (Ne.symm hij)]
      simpa only [Matrix.sub_apply, diag, Matrix.diagonal_apply_ne _ hij, sub_zero, hd]
        using hX i j
  · intro y hy
    funext i
    have h := hy i i
    simp only [Matrix.sub_apply, diag, Matrix.diagonal_apply_eq, entryDepth_one,
      le_refl, if_true] at h
    exact (residueMap_teichmuller F (y i)).symm.trans
      ((residueMap_eq_residueMap_iff F (a i) (teichmuller F (y i))).mpr h).symm

theorem scaled_digit_mem {r : ℤ} {A : Matrix (Fin 3) (Fin 3) F}
    (hA : InIwahoriPower F r A) (x : Fin 3 → ResidueField F) :
    InIwahoriPower F r (A * diag F x) := by
  simpa only [add_zero] using IwahoriTraceDual.mul_mem F hA (diag_mem F x)

theorem exists_unique_scaled_digit {r : ℤ} {A B : Matrix (Fin 3) (Fin 3) F}
    (hA : InIwahoriPower F r A) (hB : InIwahoriPower F (-r) B)
    (hAB : A * B = 1) (hBA : B * A = 1)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : InIwahoriPower F r X) :
    ∃! x, InIwahoriPower F (r + 1) (X - A * diag F x) := by
  have hBX : InIwahoriPower F 0 (B * X) := by
    simpa only [neg_add_cancel] using IwahoriTraceDual.mul_mem F hB hX
  obtain ⟨x, hx, hu⟩ := exists_unique_digit F (B * X) hBX
  refine ⟨x, ?_, fun y hy => hu y ?_⟩
  · simpa only [mul_sub, ← mul_assoc, hAB, one_mul] using IwahoriTraceDual.mul_mem F hA hx
  · simpa only [neg_add_cancel_left, mul_sub, ← mul_assoc, hBA, one_mul] using
      IwahoriTraceDual.mul_mem F hB hy

section Cubic

open CubicIwahoriBasis

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

theorem emb_digit_mem {r : ℤ} (t : E) (ht : ord E t = (r : WithTop ℤ))
    (x : Fin 3 → ResidueField F) :
    InIwahoriPower F r (emb F E hdeg hres pi hpi t * diag F x) := by
  apply scaled_digit_mem
  rw [emb_mem_iff, mem_lattice, ht]

theorem exists_unique_emb_digit {r : ℤ} (t : E) (ht : ord E t = (r : WithTop ℤ))
    (X : Matrix (Fin 3) (Fin 3) F) (hX : InIwahoriPower F r X) :
    ∃! x, InIwahoriPower F (r + 1) (X - emb F E hdeg hres pi hpi t * diag F x) := by
  have ht0 : t ≠ 0 := (ord_ne_top_iff E).mp (by rw [ht]; simp)
  refine exists_unique_scaled_digit F (B := emb F E hdeg hres pi hpi t⁻¹)
    ?_ ?_ ?_ ?_ X hX
  · rw [emb_mem_iff, mem_lattice, ht]
  · rw [emb_mem_iff, mem_lattice, ord_inv, ht]
    simp
  · rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
  · rw [← map_mul, inv_mul_cancel₀ ht0, map_one]

end Cubic

end GL3LLC.IwahoriDigits
