import GL3LLC.FourierCriticalProduct
import GL3LLC.FourierFormalTransport

/-!
# The identity coordinate in the stationary determinant

For the polynomial X the scalar map is the identity. Evaluation on the
unique coset identifies the induced representation with the original
line. Exactness of the transform transports this identification to D.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary

open LocalWeil FiniteGaloisRepresentations LaurentEmbedding LaurentEmbedding.Extension
open CategoryTheory

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The polynomial X contributes the original line determinant. -/
theorem identity_coordinate (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
    (hT : 0 < (polynomialEval k (Polynomial.X : k[X])).order)
    (hd : LaurentSeries.derivative k (polynomialEval k (Polynomial.X : k[X])) ≠ 0)
    (χ : LocalQuasiCharData k⸨X⸩) :
    substitutionD ψ (polynomialEval k Polynomial.X) hT hd χ = lineD ψ χ := by
  let T := polynomialEval k Polynomial.X
  have hX : T = HahnSeries.single 1 1 := by
    unfold T
    rw [polynomialEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      parameterUnit_val]
  have h1 : T.order = 1 := by rw [hX, HahnSeries.order_single one_ne_zero]
  have he (x : k⸨X⸩) : embed T hT x = x := by
    exact (eq_embed T hT (RingHom.id _) (fun _ => rfl) hX.symm
      (fun y => by rw [h1, one_mul]; rfl) x).symm
  letI := (separable_iff T hT).mpr hd
  let ξ : LocalQuasiCharData (Extension T hT) := χ
  have hdeg : Module.finrank k⸨X⸩ (Extension T hT) = 1 := by
    rw [degree, h1]
    rfl
  have hpull : pullLine k⸨X⸩ (Extension T hT) ξ.character = χ.character := by
    ext u
    rw [pullLine_apply]
    have hu : Units.map (algebraMap k⸨X⸩ (Extension T hT)).toMonoidHom u =
        (show (Extension T hT)ˣ from u) := by
      apply Units.ext
      exact he u
    rw [hu]
    rfl
  obtain ⟨i⟩ := degree_one_induction k⸨X⸩ (Extension T hT) hdeg ξ.character
  rw [hpull] at i
  let L : WeilObject k⸨X⸩ := ⟨lineRep (lift k⸨X⸩ χ.character), smooth_line _ χ⟩
  have hi : (substitutionObject T hT hd χ).val ≅ L.val := i
  rw [substitutionD_object ψ hψ, ← virtualLift_class (Invariants.D ψ) (Invariants.D_exact ψ hψ),
    virtualClass_iso hi, virtualLift_class]
  exact Invariants.D_simple ψ hψ L (irreducible_line _ χ)

end GL3LLC.Fourier.Stationary
