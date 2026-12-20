import GL3LLC.FourierBridge

/-!
# The rank-one determinant and its polynomial trace expression

The modified epsilon formula gives the transform determinant for every
line. The coefficient expression uses all normalized polynomials of the
required degree. The finite-sum comparison includes the extra minus
sign for unramified characters.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil FiniteGaloisRepresentations FourierNewton

noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (χ : LocalQuasiCharData k⸨X⸩)

local notation "L" => lineRep (lift k⸨X⸩ χ.character)

/-- The value on the target parameter of the actual rank-one
input's transform determinant. -/
def lineD : ℂ := fourierD k ψ L (smooth_line _ χ) (irreducible_line _ χ)

theorem lineD_ne_zero : lineD ψ χ ≠ 0 := fourierD_ne_zero _ _ _ _ _

include hψ in
theorem rank_one_bridge :
    phi k ψ L (smooth_line _ χ) (irreducible_line _ χ) =
      numerical k⸨X⸩ L (dt k ψ hψ) (atParameter k) :=
  phi_numerical _ _ hψ L _ _

include hψ in
theorem lineD_eq :
    lineD ψ χ = (-1 : ℂ)^(χ.conductor - 1 + 1) *
      numerical k⸨X⸩ L (dt k ψ hψ) (atParameter k) := by
  rw [← rank_one_bridge ψ hψ χ,phi,lineRep_finrank,line_swan,Nat.add_comm 1,sign_cancel]
  rfl

include hψ in
theorem lineD_formula (γ : AdmissibleGamma k⸨X⸩ χ (dt k ψ hψ)) :
    lineD ψ χ = (-1 : ℂ)^(χ.conductor - 1 + 1) *
      ((residueCard k⸨X⸩ : ℂ) ^ ((χ.conductor:ℂ)/2) * deltaFinite χ (dt k ψ hψ) γ *
        (if χ.conductor = 0 then -(χ.character (parameterUnit k):ℂ) else 1)) := by
  rw [lineD_eq ψ hψ, numerical_line _ _ _ γ, atParameter_rec]

include hψ in
theorem lineD_unramified (hc : χ.conductor = 0) :
    lineD ψ χ = (χ.character (parameterUnit k) : ℂ) := by
  let γ := gammaDt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) χ
  rw [lineD_formula ψ hψ χ γ,if_pos hc,deltaFinite_conductor_zero _ _ hc,
    show γ.val = parameterUnit k ^ χ.conductor from rfl]
  simp [hc]

include hψ in
theorem lineD_one :
    lineD ψ (trivialQuasiCharData k⸨X⸩) = 1 := by
  rw [lineD_unramified ψ hψ _ rfl]
  rfl

section Traces

variable [Fintype k] [DecidableEq k]

/-- The signed top coefficient in the zero-cycle trace computation. -/
def traceDet (N : ℕ) (f : ℕ → k) : ℂ :=
  (-1 : ℂ) ^ (χ.conductor - 1 + N + 1) *
    traceSum χ (residuePsi k ψ) (χ.conductor - 1) N f

include hψ in
theorem traceDet_linear (f : ℕ → k) (hf : f 1 = 1) :
    traceDet ψ χ 0 f = lineD ψ χ := by
  rw [traceDet,Nat.add_zero,lineD_eq ψ hψ]
  have he := linear_numerical χ (residuePsi k ψ) (residuePsi_ne_one k ψ hψ)
    (atParameter k) (atParameter_rec k)
  rw [traceSum_linear _ _ _ (by omega) _ rfl] at he
  rw [traceSum_linear _ _ _ (by omega) _ hf, he]
  rfl

include hψ in
theorem traceDet_polynomial (N : ℕ) (f : ℕ → k) (b : kˣ)
    (hb : (b:k) = ((N+1:ℕ):k) * f (N+1)) :
    traceDet ψ χ N f = (-1 : ℂ)^N * G N f (residuePsi k ψ) *
      (χ.character (constantUnit k b * parameterUnit k ^ N) : ℂ) * lineD ψ χ := by
  rw [← traceDet_linear ψ hψ χ (fun _ => 1) rfl, traceDet, traceDet,
    traceSum_polynomial _ _ _ N (by omega) _ b hb,Nat.add_zero,
    show χ.conductor - 1 + N + 1 = N + (χ.conductor - 1 + 1) by omega,_root_.pow_add]
  ring

end Traces
end
end GL3LLC.Fourier
