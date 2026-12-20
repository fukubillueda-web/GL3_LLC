import GL3LLC.Section17IwahoriPowers

/-!
# Trace duality for the standard Iwahori filtration

The product and trace bounds hold at all integer indices. Testing the
trace pairing on a matrix supported at a single entry gives the converse
bound on the transposed entry of the dual matrix.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.IwahoriTraceDual

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Products add the Iwahori layer indices. -/
theorem mul_mem {r s : ℤ} {X Y : Matrix (Fin 3) (Fin 3) F}
    (hx : InIwahoriPower F r X) (hy : InIwahoriPower F s Y) :
    InIwahoriPower F (r + s) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  apply sum_mem_lattice F
  intro k _
  exact lattice_antitone F (show entryDepth (r + s) i j ≤
    entryDepth r i k + entryDepth s k j by unfold entryDepth; omega)
    (mul_mem_lattice F (hx i k) (hy k j))

/-- Every diagonal entry has scalar depth at least `⌈r/3⌉`. -/
theorem trace_mem {r : ℤ} {X : Matrix (Fin 3) (Fin 3) F}
    (hx : InIwahoriPower F r X) : X.trace ∈ lattice F ((r + 2) / 3) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply sum_mem_lattice F
  intro i _
  simpa only [entryDepth, add_sub_cancel_right] using hx i i

theorem single_mem {r : ℤ} (i j : Fin 3) {x : F} (hx : x ∈ lattice F (entryDepth r i j)) :
    InIwahoriPower F r (Matrix.single i j x) := by
  intro a b
  rw [Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact hx
  · simp

/-- Triviality on a scalar lattice bounds the valuation of the multiplier. -/
private theorem mem_dual_lattice (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (a : ℤ) (y : F) (h : ∀ x ∈ lattice F a, ψ.character (x * y) = 1) :
    y ∈ lattice F (1 - a) := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hy)
  have htriv : AddCharTrivialOnLattice F ψ.character (v + a) := by
    intro x hx
    simpa only [div_mul_cancel₀ _ hy] using
      h (x / y) ((div_mem_lattice_iff F y x v a hv.symm).mpr hx)
  have hle := (ψ.trivialOnLattice_iff (v + a)).mp htriv
  rw [mem_lattice, ← hv, WithTop.coe_le_coe]
  omega

/-- For an additive character of conductor `-1`, the trace annihilator
of layer `r` is exactly layer `1 - r`. -/
theorem trace_dual (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (r : ℤ) (Y : Matrix (Fin 3) (Fin 3) F) :
    (∀ X, InIwahoriPower F r X → ψ.character (Matrix.trace (X * Y)) = 1) ↔
      InIwahoriPower F (1 - r) Y := by
  constructor
  · intro h i j
    rw [show entryDepth (1 - r) i j = 1 - entryDepth r j i by unfold entryDepth; omega]
    apply mem_dual_lattice F ψ hψ
    intro x hx
    simpa only [Matrix.trace_single_mul, smul_eq_mul] using
      h _ (single_mem F j i hx)
  · intro hy X hx
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    simpa only [show (r + (1 - r) + 2) / 3 = 1 by omega] using
      trace_mem F (mul_mem F hx hy)

end GL3LLC.IwahoriTraceDual
