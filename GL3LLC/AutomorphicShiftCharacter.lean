import GL3LLC.CubicRebase
import GL3LLC.IwahoriDeterminantPhase

/-!
# Conjugation and scalar shifts of a simple character

On the deep Iwahori group the determinant twist is the trace character
of the scalar matrix. Trace duality then identifies the required
equality of characters with a matrix congruence.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriDeterminantPhase IwahoriUnits
open Section17IwahoriPowers Section17StratumConjugation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (b : ℕ) (hm : m = 4*b) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (hs : A.IsSimple ψ) (ν : LocalQuasiCharData F) (d : ℕ) (hν : ν.conductor = d+1)
  (hd : 3*d < m) (c : F) (hlin : TwistCoefficient F ψ ν c)
  (g : Group3 F) (hg : g ∈ U F 1 (by decide))

include hm hs hν hd hlin in
/-- The determinant twist adds the scalar matrix to the trace parameter. -/
theorem shift_character (u : Group3 F) (hu : u ∈ U F (2*(b:ℤ)+1) (by omega))
    (hH : u ∈ A.H) :
    A.θ ⟨u,hH⟩ * ν.character (Matrix.GeneralLinearGroup.det u) =
      ψ.character ((A.matrix + algebraMap F (Mat F) c) * (u.val - 1)).trace := by
  have hdeep : u ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) :=
    U_antitone F _ _ (by omega) hu
  have hdet := det_phase F ψ ν c hlin (r := 2*(b:ℤ)+1) (by omega) (by omega) (by omega)
    (u.val - 1) hu (Matrix.GeneralLinearGroup.det u) (by rw [add_sub_cancel]; rfl)
  rw [hs u hdeep, hdet, add_mul, Matrix.trace_add, ← Algebra.smul_def, Matrix.trace_smul,
    smul_eq_mul, ContinuousAddChar.map_add_eq_mul]

include hm hψ hs hν hd hlin hg in
/-- Equality of the conjugated and twisted restrictions detects precisely
the congruence of their parameters modulo the trace dual layer. -/
theorem shift_character_iff :
    (∀ u ∈ U F (2*(b:ℤ)+1) (by omega), ∀ h : g⁻¹*u*g ∈ A.H, ∀ hu : u ∈ A.H,
      A.θ ⟨g⁻¹*u*g,h⟩ = A.θ ⟨u,hu⟩ * ν.character (Matrix.GeneralLinearGroup.det u)) ↔
    InIwahoriPower F (-2 * (b:ℤ))
      (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)) := by
  let Y := g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)
  have hle : U F (2*(b:ℤ)+1) (by omega) ≤ U F ((m/2+1 : ℕ) : ℤ) (by omega) :=
    U_antitone F _ _ (by omega)
  have hH : U F ((m/2+1 : ℕ) : ℤ) (by omega) ≤ A.H :=
    deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m
  have hl := conj_layers g (order_of_sub_one F (by decide : (0:ℤ) < 1) hg)
    (order_of_sub_one F (by decide : (0:ℤ) < 1) ((U F 1 (by decide)).inv_mem hg))
  have hconj (u : Group3 F) (hu : u ∈ U F (2*(b:ℤ)+1) (by omega)) :
      g⁻¹*u*g ∈ U F ((m/2+1 : ℕ) : ℤ) (by omega) :=
    (conj_U g hl _ _ _).mpr (by simpa [mul_assoc] using hle hu)
  have heq (u : Group3 F) (hu : u ∈ U F (2*(b:ℤ)+1) (by omega))
      (h : g⁻¹*u*g ∈ A.H) (hu' : u ∈ A.H) :
      A.θ ⟨g⁻¹*u*g,h⟩ = A.θ ⟨u,hu'⟩ * ν.character (Matrix.GeneralLinearGroup.det u) ↔
        ψ.character ((u.val - 1) * Y).trace = 1 := by
    have ht := trace_parameter_conjugation F g⁻¹ u A.matrix
    rw [inv_inv] at ht
    unfold Y
    rw [hs _ (hconj u hu), ht, A.shift_character b hm ψ hs ν d hν hd c hlin u hu hu',
      Matrix.trace_mul_comm (u.val - 1), sub_mul, Matrix.trace_sub]
    change _ ↔ ψ.character.toAddChar (_ - _) = 1
    rw [AddChar.map_sub_eq_div, div_eq_one]
    rfl
  have hdual := IwahoriTraceDual.trace_dual F ψ hψ (2*(b:ℤ)+1) Y
  rw [show 1 - (2*(b:ℤ)+1) = -2*(b:ℤ) by omega] at hdual
  refine Iff.trans ?_ hdual
  constructor
  · intro h X hX
    have hu := oneAdd_mem F _ (by omega : 0 < 2*(b:ℤ)+1) X hX
    have h₁ := hH (hconj _ hu)
    have h₂ := hH (hle hu)
    simpa only [oneAdd_val, add_sub_cancel_left] using
      (heq _ hu h₁ h₂).mp (h _ hu h₁ h₂)
  · intro h u hu h₁ h₂
    exact (heq u hu h₁ h₂).mpr (h _ hu)

end GL3LLC.CubicParameter
