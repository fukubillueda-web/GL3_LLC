import GL3LLC.FourierStationaryStalk
import GL3LLC.FourierInductionReduction

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary
open LocalWeil CubicInductionConstant Invariants PolynomialStalk LaurentEmbedding
noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

variable (f : k[X]) (h0 : f.coeff 0 = 0) (hn : 0 < f.natDegree)
  (hp : ¬ ringChar k ∣ f.natDegree)

omit [Finite k] in
include h0 in
theorem rebuild : FourierNewton.poly f.coeff f.natDegree = f := by
  have h := f.as_sum_range_C_mul_X_pow
  rw [Finset.sum_range_succ', h0,map_zero,zero_mul,add_zero] at h
  exact h.symm

include hψ h0 hn hp in
theorem polynomial_fourier (χ η : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ (polynomialEval k f) (originPos f h0 hn) (originSep f hn hp) χ /
      substitutionD ψ (polynomialEval k f) (originPos f h0 hn) (originSep f hn hp) η =
        ((χ.character / η.character) (Units.mk0 (LaurentSeries.derivative k (polynomialEval k f))
          (originSep f hn hp)) : ℂ) * (lineD ψ χ / lineD ψ η) := by
  classical
  letI := Fintype.ofFinite k
  let φ := (χ.character / η.character).toMonoidHom
  let b := Units.mk0 _ (critical_leading_nonzero f _ hn rfl hp)
  let a := constantUnit k b * parameterUnit k ^ (f.natDegree - 1)
  have hb : (b:k) = (↑(f.natDegree - 1 + 1 : ℕ) : k) * f.coeff (f.natDegree - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]
    rfl
  have hs := stationary_ratio ψ hψ f h0 hn hp χ η
  have hq := PolynomialStalk.ratio χ (residuePsi k ψ) (residuePsi_ne_one k ψ hψ)
    η (f.natDegree - 1) f.coeff b hb
  rw [Nat.sub_add_cancel hn, rebuild f h0, linear_stalk ψ hψ, linear_stalk ψ hψ, hs] at hq
  let d := polynomialUnit (Polynomial.derivative f)
  have he : Units.mk0 (LaurentSeries.derivative k (polynomialEval k f))
      (originSep f hn hp) = d := by
    apply Units.ext
    rw [Units.val_mk0, polynomialEval_derivative]
    exact (polynomialUnit_val _ (critical_derivative_spec f _ hn rfl hp).1).symm
  have hc : criticalProduct φ (Polynomial.derivative f) = φ a / φ d :=
    criticalProduct_derivative φ f _ hn rfl hp
  rw [he]
  apply mul_right_cancel₀ (criticalProduct φ (Polynomial.derivative f)).ne_zero
  rw [hq,hc,Units.val_div_eq_div_val]
  change (φ a : ℂ) * _ = (φ d : ℂ) * _ * ((φ a : ℂ) / (φ d : ℂ))
  rw [mul_right_comm,mul_div_cancel₀ _ (φ d).ne_zero]

omit [Finite k] in
theorem eval_parameter :
    Polynomial.aeval (HahnSeries.single (1:ℤ) (1:k)) f = polynomialEval k f := by
  rw [polynomialEval,Polynomial.coe_eval₂RingHom,parameterUnit_val,Polynomial.aeval_def]
  have hc : algebraMap k (HahnSeries ℤ k) = HahnSeries.C := by
    apply RingHom.ext
    intro x
    simp [RingHom.algebraMap_toAlgebra]
  rw [hc]

variable (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0)
  (χ η : LocalQuasiCharData k⸨X⸩)

theorem coordinate_value (x : k⸨X⸩ˣ) :
    (coordinate T hT χ).character x = χ.character (Units.map (embed T hT).toMonoidHom x) :=
  rfl

theorem ratio_val (x : k⸨X⸩ˣ) :
    ((χ.character / η.character) x : ℂ) = (χ.character x : ℂ) / (η.character x : ℂ) :=
  Units.val_div_eq_div_val _ _

include hψ in
/-- The extension need not be tame. The auxiliary degree is prime to
p, while the ramification index is the order of the original series. -/
theorem formal_fourier :
    substitutionD ψ T hT hd χ / substitutionD ψ T hT hd η =
      ((χ.character / η.character) (Units.mk0 (LaurentSeries.derivative k T) hd) : ℂ) *
        (lineD ψ χ / lineD ψ η) := by
  obtain ⟨v,P,hv,_,_,h1,_,hz,hprime,hval,_,_⟩ :=
    substitutionD_polynomial_approx ψ hψ T hT hd
  have hn : 0 < P.natDegree :=
    Nat.pos_of_ne_zero (fun e => hprime (e.symm ▸ dvd_zero p))
  rw [← ringChar.eq k p] at hprime
  have he : embed v hv (polynomialEval k P) = T := by
    rw [← eval_parameter, ← Polynomial.aeval_algHom_apply, embed_X, hval]
  have hc' (ξ : LocalQuasiCharData k⸨X⸩) : substitutionD ψ T hT hd ξ =
      substitutionD ψ (polynomialEval k P) (originPos P hz hn) (originSep P hn hprime)
        (coordinate v hv ξ) :=
    substitutionD_coordinate ψ hψ T hT hd _ _ _ v hv h1 he ξ
  rw [hc' χ, hc' η, polynomial_fourier ψ hψ P hz hn hprime]
  let a := Units.mk0 (LaurentSeries.derivative k (polynomialEval k P)) (originSep P hn hprime)
  let b := Units.mk0 (LaurentSeries.derivative k v) (uniformizer_derivative v hv h1)
  let u := Units.map (embed v hv).toMonoidHom a
  have hchain : Units.mk0 (LaurentSeries.derivative k T) hd = u * b := by
    apply Units.ext
    exact (congrArg (LaurentSeries.derivative k) he.symm).trans
      (derivative_embed v hv (polynomialEval k P))
  have hline (ξ : LocalQuasiCharData k⸨X⸩) :
      lineD ψ (coordinate v hv ξ) = (ξ.character b : ℂ) * lineD ψ ξ :=
    (div_eq_iff (lineD_ne_zero ψ ξ)).mp
      (rank_one_coordinate ψ hψ (linear_bridge ψ hψ) v hv h1 ξ)
  rw [hline χ,hline η,hchain,map_mul,Units.val_mul,
    ratio_val,coordinate_value,coordinate_value,ratio_val,ratio_val,
    ← div_mul_div_comm (χ.character b : ℂ),← mul_assoc]

include hψ in
/-- Compatibility for the actual induced lines on a totally ramified
Laurent extension, without the determinant formula for local cycles. -/
theorem total_compatibility :
    Invariants.quotient ψ hψ (Multiplicative.ofAdd
      (virtualClass (substitutionObject T hT hd χ) -
        virtualClass (substitutionObject T hT hd η))) = 1 :=
  induction_of_fourier_ratio ψ hψ (linear_bridge ψ hψ) T hT hd χ η
    (formal_fourier ψ hψ T hT hd χ η)

end
end GL3LLC.Fourier.Stationary
