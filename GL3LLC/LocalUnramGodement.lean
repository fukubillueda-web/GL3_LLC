import GL3LLC.LocalGJIntegrals

/-!
# Godement–Jacquet on scalar shells of a compact coefficient

Extend the finite test by zero, apply the normalized classical Laurent
equation, and cancel the common positive volume of a congruence coset.
The outer-shell specialization then follows by finite orthogonality.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.LocalUnram

open GodementJacquet RankThree
open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Finite quotient form of the local functional equation. The two
Laurent polynomials used here are computed in `GJ.primal` and
`GJ.dual_integral`. The determinant orders on the dual side are
3(n − M), and each matrix residue class has additive measure q^(-9M). -/
theorem functional_equation (a : AutoClass F) (ω : ContinuousQuasiChar F)
    (hω : a.Scalar ω) (π : Fˣ) (hπ : ord F (π:F) = 1)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
    {M : ℕ} (hM : 0 < M) (χ : GM F M → ℂ) (hc : CompactCoefficient F a χ)
    (Φ : GM F M → ℂ)
    (hs : (Function.support (dual F (matrixPhase F M π ψ) Φ χ)).Finite)
    (s : ℂ) :
    a.standardEpsilon ψ s * (∑ g, Φ g * χ g⁻¹) =
      ∑' n : ℕ, (ω π:ℂ)^((M:ℤ)-n) *
        (residueCard F:ℂ) ^ (3*((M:ℂ)-n)*(2-s)) *
        ((residueCard F:ℂ)^(9*M))⁻¹ *
        dual F (matrixPhase F M π ψ) Φ χ n := by
  letI : MeasurableSpace (Mat F) := borel _
  letI : BorelSpace (Mat F) := ⟨rfl⟩
  letI : MeasurableSpace (Group3 F) := borel _
  letI : BorelSpace (Group3 F) := ⟨rfl⟩
  obtain ⟨μ,dg,hμ,hdg,hd,hfe⟩ := GJ.laurent_equation F a.out ψ
  obtain ⟨f,hf,hc',hk,hw⟩ := GJ.sum_data F χ ω a hω hc
  obtain ⟨hp,hp'⟩ := GJ.primal F χ Φ dg f hM hk
  obtain ⟨hq,hq'⟩ := GJ.dual_integral F χ Φ ω dg f hM hk π hπ ψ hψ μ hd hc' hw hs
  have he := hfe (GJ.liftTest F Φ) f (GJ.lift_schwartz F Φ) hf hp hq s
  rw [hp',hq',mul_left_comm] at he
  exact mul_left_cancel₀ (GJ.fiber_nonzero F dg hM) he

def deltaOne (M : ℕ) (g : GM F M) : ℂ := if g = 1 then 1 else 0

theorem primal_delta {M : ℕ} (χ : GM F M → ℂ) :
    (∑ g, deltaOne F M g * χ g⁻¹) = χ 1 := by
  simp [deltaOne, ite_mul]

theorem dual_delta {M : ℕ} (P : ℕ → GM F M → ℂ) (χ : GM F M → ℂ) (n : ℕ) :
    dual F P (deltaOne F M) χ n = ∑ g, P n g * χ g := by
  simp [dual, deltaOne, ite_mul]

theorem dimension_ne_zero (r : ℕ) : dimension (residueCard F) r ≠ 0 := by
  letI := residueFieldFintype F
  have h : 1 < residueCard F := Fintype.one_lt_card (α := ResidueField F)
  have h' : 1 < residueCard F ^ 2 := one_lt_pow₀ h (by decide)
  unfold dimension
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne'))
    (sub_ne_zero.mpr (by exact_mod_cast h'.ne')))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

set_option maxHeartbeats 640000 in
/-- The dual integral on all scalar shells reduces to the outer one.
The matrix sum and its normalizing dimension cancel there. -/
theorem first_shell (a : AutoClass F) (ω : ContinuousQuasiChar F)
    (hω : a.Scalar ω) (π : Fˣ) (hπ : ord F (π:F) = 1)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
    {r M : ℕ} (hM : 0 < M) (χ : GM F M → ℂ) (hc : CompactCoefficient F a χ)
    (hd : χ 1 = dimension (residueCard F) r)
    {T : Type} [Group T] [Fintype T] (p θ : T → ℂ)
    (H : FiniteType (residueCard F) r M (matrixPhase F M π ψ) χ p θ) (s : ℂ) :
    a.standardEpsilon ψ s =
      (ω π:ℂ)^M * (residueCard F:ℂ)^(3*(M:ℂ)*(2-s)) *
        ((residueCard F:ℂ)^(9*M))⁻¹ * ((residueCard F:ℂ)^(3*M) * ∑ t, p t * θ t) := by
  have hv (n : ℕ) (hn : n ≠ 0) :
      dual F (matrixPhase F M π ψ) (deltaOne F M) χ n = 0 := by
    rw [dual_delta, H.inner_zero n (Nat.pos_of_ne_zero hn)]
  have hfin : (Function.support (dual F (matrixPhase F M π ψ) (deltaOne F M) χ)).Finite := by
    apply (Set.finite_singleton 0).subset
    intro n hn
    exact by_contra fun h => hn (hv n h)
  have he := functional_equation F a ω hω π hπ ψ hψ hM χ hc (deltaOne F M) hfin s
  rw [primal_delta, hd, tsum_eq_single 0, Nat.cast_zero, sub_zero, zpow_natCast,
    Nat.cast_zero, sub_zero, dual_delta, H.matrix_gauss] at he
  · apply mul_right_cancel₀ (dimension_ne_zero F r)
    rw [he]
    ring
  · intro n hn
    rw [hv n hn, mul_zero]

end
end GL3LLC.LocalUnram
