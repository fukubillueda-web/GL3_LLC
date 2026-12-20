import GL3LLC.FourierStationaryExtension
import GL3LLC.FourierConstantTrace

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants PolynomialStalk LaurentConstants ArtinTraceCharacter
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

variable {K : Type} [Field K] [Finite K] (f : k →+* K)

namespace Residue

/-- Finite direct image of a Weil local system under k((t)) ⊂ K((t)),
i.e. finite-index induction along the coefficientwise embedding. -/
axiom push (f : k →+* K) (A : WeilObject K⸨X⸩) : WeilObject k⸨X⸩

/-- Mackey restriction to common inertia, in successive Frobenius cosets. -/
axiom fixed_orbit (f : k →+* K) (he : ramificationIndex k⸨X⸩ (Extension f) = 1)
    (A : WeilObject K⸨X⸩) :
    ∃ e : inertiaFixed k⸨X⸩ (push f A).val ≃ₗ[ℂ]
        (Fin (constDegree f) → inertiaFixed K⸨X⸩ A.val),
      e.conj (inertiaFixedAction k⸨X⸩ (push f A).val (atParameter k)) =
        ResidueBlock.cyc _ (inertiaFixedAction K⸨X⸩ A.val (atParameter K))

/-- Deligne, Theorem 4.1(3), p. 535. Apply induction to the virtual
difference of two smooth modules of equal dimension. -/
axiom epsilon_zero (f : k →+* K) (A B : WeilObject K⸨X⸩)
    (h : Module.finrank ℂ A.val = Module.finrank ℂ B.val) (φ : LocalAddCharData k⸨X⸩) :
    epsilon k⸨X⸩ (push f A).val φ 0 / epsilon k⸨X⸩ (push f B).val φ 0 =
      epsilon K⸨X⸩ A.val (traceAddCharData k⸨X⸩ (Extension f) φ) 0 /
        epsilon K⸨X⸩ B.val (traceAddCharData k⸨X⸩ (Extension f) φ) 0

variable [CharP K p]

/-- Proper base change for vanishing cycles of a finite direct image
and projection formula for the kernel defined over k. The return
element is the transfer of Frobenius, with the same reciprocity class. -/
axiom cycles_orbit (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
    (f : k →+* K) (he : ramificationIndex k⸨X⸩ (Extension f) = 1)
    (A : WeilObject K⸨X⸩) :
    ∃ g : W K⸨X⸩, recMap K⸨X⸩ g = parameterUnit K ∧
      ∃ e : (FT ψ (push f A)) ≃ₗ[ℂ] (Fin (constDegree f) → (FT ψ A)),
        e.conj ((FT ψ (push f A)).ρ (atParameter k)) = ResidueBlock.cyc _ ((FT ψ A).ρ g)

omit [Finite k] in
theorem degree_pos : 0 < constDegree f := by
  rw [← Extension.degree]
  exact Module.finrank_pos

private theorem det_conj_neg {V U : Type} [AddCommGroup V] [AddCommGroup U]
    [Module ℂ V] [Module ℂ U] (A : Module.End ℂ V) (e : V ≃ₗ[ℂ] U) :
    LinearMap.det (-(e.conj A)) = LinearMap.det (-A) := by
  rw [← map_neg]
  exact LinearMap.det_conj (-A) e

theorem fixed_det (A : WeilObject K⸨X⸩) :
    LinearMap.det (-inertiaFixedAction k⸨X⸩ (push f A).val (atParameter k)) =
      LinearMap.det (-inertiaFixedAction K⸨X⸩ A.val (atParameter K)) := by
  obtain ⟨e,he⟩ := fixed_orbit f (Extension.ramification f) A
  rw [← det_conj_neg _ e,he,ResidueBlock.det_neg_cyc _ (degree_pos f)]

include hψ in
theorem phi_push (A : WeilObject K⸨X⸩) : Phi ψ (push f A) = Phi ψ A := by
  obtain ⟨g,hg,e,he⟩ := cycles_orbit ψ hψ f (Extension.ramification f) A
  have hr : recMap K⸨X⸩ (g / atParameter K) ∈ unitFiltration K⸨X⸩ 1 := by
    rw [map_div,hg,atParameter_rec,div_self']
    exact Subgroup.one_mem _
  have ht := det_tame ψ hψ A _ hr
  rw [map_div,div_eq_one] at ht
  apply Units.ext
  rw [Phi_det ψ hψ,← det_conj_neg _ e,he,
    ResidueBlock.det_neg_cyc _ (degree_pos f),← neg_one_smul ℂ,LinearMap.det_smul,
    Invariants.Classical.rank ψ hψ,Phi,Units.val_mul,Units.val_pow_eq_pow_val,D,← ht]
  rfl

theorem e_push (A B : WeilObject K⸨X⸩)
    (h : Module.finrank ℂ A.val = Module.finrank ℂ B.val) :
    E ψ hψ (push f A) / E ψ hψ (push f B) = E ψ hψ A / E ψ hψ B := by
  have he := epsilon_zero f A B h (dt k ψ hψ)
  rw [trace_constant_dt ψ hψ f] at he
  apply Units.ext
  simp only [E,Units.val_div_eq_div_val,Units.val_mk0,numerical_eq _ _ _ (dt_conductor k ψ hψ),
    numerical_eq _ _ _ (dt_conductor K ψ hψ),
    fixed_det, ← div_mul_div_comm]
  rw [he]

theorem compatibility (A B : WeilObject K⸨X⸩)
    (h : Module.finrank ℂ A.val = Module.finrank ℂ B.val) :
    quotient ψ hψ (Multiplicative.ofAdd (virtualClass (push f A) - virtualClass (push f B))) = 1 ↔
    quotient ψ hψ (Multiplicative.ofAdd (virtualClass A - virtualClass B)) = 1 := by
  rw [quotient_diff,quotient_diff,phi_push ψ hψ,phi_push ψ hψ,e_push ψ hψ f A B h]

end Residue

end
end GL3LLC.Fourier.Stationary
