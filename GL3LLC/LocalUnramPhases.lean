import GL3LLC.LocalUnramCard
import GL3LLC.LocalUnramResidues

/-!
# Matrix Fourier phases on integral lifts

The outer-shell phase is a class function. Every inner shell is
invariant under penultimate-level translations. The nontriviality of
the top base character is obtained from its exact conductor.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def liftTrace {M : ℕ} (g : GM F M) : ringOfIntegers F :=
  (Ideal.Quotient.mk_surjective g.val.trace).choose

def closeTrace {M : ℕ} (x y : GM F M) : Prop :=
  (liftTrace F y : F) - liftTrace F x ∈ lattice F ((M:ℤ)-1)

variable (π : Fˣ) (hπ : ord F (π:F) = 1) (ψ : LocalAddCharData F)
  (hψ : ψ.conductor = 0)

theorem phase_conjugate (M n : ℕ) (a x : GM F M) :
    matrixPhase F M π ψ n (a * x * a⁻¹) = matrixPhase F M π ψ n x := by
  have ht : (a*x*a⁻¹).val.trace = x.val.trace := by
    rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
  let f (z : R F M) : ℂ :=
    let t : ringOfIntegers F := (Ideal.Quotient.mk_surjective z).choose
    ψ.character (((π:F)^n * (t:F)) / (π:F)^M)
  exact congrArg f ht

include hπ hψ in
private theorem deep_value (M n : ℕ) (hn : 0 < n) (x : F)
    (hx : x ∈ lattice F ((M:ℤ)-1)) :
    ψ.character (((π:F)^n * x) / (π:F)^M) = 1 := by
  have hpow : ord F ((π:F)^M) = ((M:ℤ):WithTop ℤ) := by rw [ord_pow, hπ]; simp
  have hp : (π:F)^n ∈ lattice F (n:ℤ) := by rw [mem_lattice, ord_pow, hπ]; simp
  apply (ψ.trivialOnLattice_iff 0).mpr (by omega)
  rw [div_mem_lattice_iff F _ _ _ _ hpow]
  exact lattice_antitone F (by omega) (mul_mem_lattice F hp hx)

include hπ hψ in
theorem phase_inner (M n : ℕ) (hn : 0 < n) (x y : GM F M) (h : closeTrace F x y) :
    matrixPhase F M π ψ n y = matrixPhase F M π ψ n x := by
  have hv := deep_value F π hπ ψ hψ M n hn _ h
  rw [mul_sub, sub_div] at hv
  change ψ.character.toAddChar _ = _ at hv
  rw [ψ.character.toAddChar.map_sub_eq_div] at hv
  exact congrArg Units.val (div_eq_one.mp hv)

include hπ hψ in
theorem phase_one {M : ℕ} (hm : M = 1) (n : ℕ) (hn : 0 < n) (g : GM F M) :
    matrixPhase F M π ψ n g = 1 := by
  have hx : (liftTrace F g:F) ∈ lattice F ((M:ℤ)-1) := by
    rw [show (M:ℤ)-1 = 0 by omega, mem_lattice_zero_iff]
    exact (liftTrace F g).property
  exact congrArg Units.val (deep_value F π hπ ψ hψ M n hn _ hx)

def inverseTop (ν : ContinuousQuasiChar F) (M : ℕ) (u : unitFiltration F (M-1)) :=
  (ν (u:Fˣ):ℂ)⁻¹

theorem top_nontrivial (ν : ContinuousQuasiChar F) {M : ℕ} (hm : 0 < M)
    (hν : (canonicalLocalQuasiCharData F ν).conductor = M) :
    ∃ u, inverseTop F ν M u ≠ 1 := by
  obtain ⟨x,hx,hne⟩ := (canonicalLocalQuasiCharData F ν).isConductor.exists_ne_one_of_lt
    (r := M-1) (by omega)
  refine ⟨⟨x,hx⟩, ?_⟩
  change (ν x:ℂ)⁻¹ ≠ 1
  exact fun h => hne (Units.ext (inv_eq_one.mp h))

end
end GL3LLC.LocalUnram
