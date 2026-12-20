import GL3LLC.FourierBridge
import GL3LLC.LaurentConstants
import GL3LLC.ArtinTraceCharacter

/-!
# The differential character under extension of constants

For unramified induction, the trace on Laurent series acts on the residue
of `x dt` by the trace of the constant fields.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Stationary

open ArtinTraceCharacter

/-- Pulling the `dt` character back by the trace preserves its normalization
over the larger constant field. -/
theorem trace_constant_dt {k K : Type} [Field k] [Finite k] [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
    (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (f : k →+* K) :
    traceAddCharData k⸨X⸩ (LaurentConstants.Extension f) (dt k ψ hψ) =
      (show LocalAddCharData (LaurentConstants.Extension f) from dt K ψ hψ) := by
  letI := f.toAlgebra
  letI := ZMod.algebra k p
  letI := ZMod.algebra K p
  letI : IsScalarTower (ZMod p) k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  apply additive_ext
  change ∀ x : K⸨X⸩, residuePsi k ψ
    ((Algebra.trace k⸨X⸩ (LaurentConstants.Extension f)
      (LaurentConstants.Extension.identify f x)).coeff (-1)) =
    residuePsi K ψ (x.coeff (-1))
  intro x
  rw [LaurentConstants.Extension.trace_coeff]
  exact congrArg ψ (Algebra.trace_trace (R := ZMod p) (S := k) (T := K) (x.coeff (-1)))

end GL3LLC.Fourier.Stationary
