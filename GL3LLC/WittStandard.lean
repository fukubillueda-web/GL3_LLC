import GL3LLC.WittSeparation
import GL3LLC.WittUnitComparison
import GL3LLC.WittPolarSurjection

/-!
# Standard polar representatives and the full quadratic unit formula

The principal character group at precision N+1 and the standard vectors
of weight at most N and length N+1 both have order q^N. Truncation and
the first unequal coefficient prove injectivity. This yields existence
without a choice of representatives modulo Frobenius minus identity.
The pole calculation then identifies the exact conductor.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.WittPolar

open Fourier HahnSeries ResidualCharThree CubicResidueData

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

def sw (χ : ContinuousQuasiChar k⸨X⸩) : ℕ :=
  (canonicalLocalQuasiCharData k⸨X⸩ χ).conductor - 1

def Represents (a : Vector k n) (χ : ContinuousQuasiChar k⸨X⸩) : Prop :=
  QuasiCharTrivialOnUnitFiltration k⸨X⸩ (χ * (character a)⁻¹) 1

theorem represents_iff (a : Vector k n) (χ : ContinuousQuasiChar k⸨X⸩) :
    Represents a χ ↔ ∀ u ∈ unitFiltration k⸨X⸩ 1, χ u = character a u :=
  ⟨fun h u hu => mul_inv_eq_one.mp (h u hu), fun h u hu => mul_inv_eq_one.mpr (h u hu)⟩

theorem Fil.exp_evaluation {a : Vector k n} {N : ℕ} (ha : Fil N a) :
    ExpEvaluation a N := character_exp2 a N ha

theorem Fil.trivial {a : Vector k n} {N : ℕ} (ha : Fil N a) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (character a) (N+1) :=
  ha.exp_evaluation.trivial ha

theorem Represents.bound {a : Vector k n} {χ : ContinuousQuasiChar k⸨X⸩}
    (h : Represents a χ) {N : ℕ} (ha : Fil N a) : sw χ ≤ N := by
  have ht : QuasiCharTrivialOnUnitFiltration _ χ (N+1) := fun u hu =>
    ((represents_iff a χ).mp h u (unitFiltration_antitone _ (by omega) hu)).trans
      (ha.trivial u hu)
  have he := ((canonicalLocalQuasiCharData k⸨X⸩ χ).trivialOnUnitFiltration_iff _).mp ht
  unfold sw
  omega

theorem Represents.exact {a : Vector k n} {χ : ContinuousQuasiChar k⸨X⸩}
    (h : Represents a χ) {N : ℕ} (ha : Fil N a) (hN : 0 < N)
    (ho : ord k⸨X⸩ (D a) = ↑(-(N:ℤ)-1)) : sw χ = N := by
  have hn := (ord_ne_top_iff k⸨X⸩).mp (show ord k⸨X⸩ (D a) ≠ ⊤ by rw [ho];simp)
  rw [ord_laurent hn,WithTop.coe_eq_coe] at ho
  unfold sw
  rw [tame_conductor_eq a N ha ha.exp_evaluation χ h hN hn ho, Nat.add_sub_cancel]

theorem Represents.weight_eq {a : Vector k n} {χ : ContinuousQuasiChar k⸨X⸩}
    (h : Represents a χ) (ha : Standard a) : weight a = sw χ := by
  have hf := (fil_iff_weight_le _ a).mpr (le_refl (weight a))
  by_cases hp : 0 < weight a
  · exact (h.exact hf hp (ord_D a _ ha rfl hp)).symm
  · exact Nat.le_antisymm (by omega) (h.bound hf)

/-- The length is chosen using the actual Swan exponent of the input.
For the tame case the length is one and the representative is zero. -/
theorem standard_representative (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃! a : Vector k (sw χ), Standard a ∧ Fil (sw χ) a ∧ Represents a χ := by
  have ht : QuasiCharTrivialOnUnitFiltration _ χ (sw χ+1) :=
    ((canonicalLocalQuasiCharData k⸨X⸩ χ).trivialOnUnitFiltration_iff _).mpr
      (by unfold sw; omega)
  obtain ⟨a,ha⟩ := covers_principal (k := k) (sw χ) (fun a => character a.val)
    (fun a => a.property.2.trivial)
    (fun a b h => Subtype.ext (standard_separates _ _ a.property.1 b.property.1 h)) χ ht
  refine ⟨a.val, ⟨a.property.1,a.property.2,(represents_iff _ _).mpr ha⟩, ?_⟩
  rintro b ⟨hb,_,hr⟩
  exact standard_separates b a.val hb a.property.1 fun x hx =>
    ((represents_iff _ _).mp hr x hx).symm.trans (ha x hx)

/-- The wild character has a standard representative, with a tame
quotient and the full order of the differential whenever the Swan
exponent is positive. -/
theorem polar_decomposition (χ : ContinuousQuasiChar k⸨X⸩) :
    ∃ (a : Vector k (sw χ)) (τ : ContinuousQuasiChar k⸨X⸩),
      Standard a ∧ Fil (sw χ) a ∧ weight a = sw χ ∧
      QuasiCharTrivialOnUnitFiltration _ τ 1 ∧ χ = τ * character a ∧
      (0 < sw χ → ord k⸨X⸩ (D a) = ↑(-((sw χ):ℤ)-1)) := by
  obtain ⟨a,⟨ha,hf,hr⟩,_⟩ := standard_representative χ
  have hw := hr.weight_eq ha
  refine ⟨a,χ * (character a)⁻¹,ha,hf,hw,hr,?_,fun hpos => ord_D a _ ha hw.symm hpos⟩
  apply ContinuousMonoidHom.ext
  intro x
  change χ x = χ x * (character a x)⁻¹ * character a x
  rw [inv_mul_cancel_right]

/-- Full unit evaluation, with arbitrary Witt length and any representative
in the given filtration. The depth r is any lower bound on the order of x. -/
theorem quadratic_unit (a : Vector k n) (N : ℕ) (ha : Fil N a)
    (χ : ContinuousQuasiChar k⸨X⸩) (h : Represents a χ)
    (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ (r:ℤ))
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1 + x) :
    (χ u : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
      (absoluteTraceThree k (LaurentSupport.residue
        (-D a * (x - x^2/2)))).val / 3) :=
  tame_unit_exp a N ha ha.exp_evaluation χ h r hr x hx u hu

end
end GL3LLC.WittPolar
