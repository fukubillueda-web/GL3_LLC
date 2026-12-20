import GL3LLC.FourierLineDet
import GL3LLC.FourierPolynomialNonzero

/-!
# Polynomial phase ratios in zero-cycle coordinates

The common scalar is nonzero by the direct computation of its
squared norm. The formula applies uniformly to wildly ramified,
tamely ramified and unramified inputs.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open FourierNewton

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
  {p : ℕ} [Fact p.Prime] [CharP k p] (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
  (N : ℕ) (f : ℕ → k) (b : kˣ) (hb : (b:k) = ((N+1:ℕ):k) * f (N+1))

include hψ hb

theorem traceDet_ne_zero (χ : LocalQuasiCharData k⸨X⸩) :
    traceDet ψ χ N f ≠ 0 := by
  have hn := G_ne_zero N f (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) (hb ▸ b.ne_zero)
  rw [traceDet_polynomial ψ hψ χ N f b hb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn)
    (Units.ne_zero _)) (lineD_ne_zero ψ χ)

theorem polynomial_ratio (χ η : LocalQuasiCharData k⸨X⸩) :
    traceDet ψ χ N f / traceDet ψ η N f =
      ((χ.character / η.character) (constantUnit k b * parameterUnit k ^ N) : ℂ) *
        (lineD ψ χ / lineD ψ η) := by
  have hn := G_ne_zero N f (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) (hb ▸ b.ne_zero)
  have hc : (-1:ℂ)^N * G N f (residuePsi k ψ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  have hdiv (v : k⸨X⸩ˣ) : ((χ.character / η.character) v : ℂ) =
      (χ.character v:ℂ) / (η.character v:ℂ) := Units.val_div_eq_div_val _ _
  rw [traceDet_polynomial ψ hψ χ N f b hb,traceDet_polynomial ψ hψ η N f b hb,
    mul_assoc (_ * _),mul_assoc ((-1:ℂ)^N * G N f (residuePsi k ψ)),
    mul_div_mul_left _ _ hc, ← div_mul_div_comm, hdiv]

end GL3LLC.Fourier
