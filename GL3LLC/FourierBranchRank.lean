import GL3LLC.FourierCriticalOrder
import GL3LLC.FourierExactInvariants
import GL3LLC.FourierChange

/-!
# Local Fourier rank at a finite branch

Inducing the constant line gives the generic permutation representation.
Subtracting the constant summand after local Fourier transform leaves the
order of the derivative, including at wildly ramified branches.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction FiniteGaloisRepresentations ArtinTraceCharacter
open LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)

/-- The constant summand of the permutation representation. -/
abbrev trivialObject (k : Type) [Field k] [Finite k] : WeilObject k⸨X⸩ :=
  ⟨_, smooth_line k⸨X⸩ (trivialQuasiCharData k⸨X⸩)⟩

include hψ in
theorem trivialObject_rank (k : Type) [Field k] [Finite k] [CharP k p] :
    Module.finrank ℂ (Invariants.FT ψ (trivialObject k)) = 1 := by
  let χ := trivialQuasiCharData k⸨X⸩
  rw [Invariants.Classical.rank ψ hψ]
  change Module.finrank ℂ (lineRep (lift k⸨X⸩ χ.character)) +
    swan k⸨X⸩ (lineRep (lift k⸨X⸩ χ.character)) = 1
  rw [lineRep_finrank, line_swan k⸨X⸩ χ]
  rfl

variable (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0)

local notation "E" => Extension T hT

/-- The generic permutation representation of the branch defined by T. -/
abbrev branchInd (hd : LaurentSeries.derivative k T ≠ 0) : WeilObject k⸨X⸩ :=
  letI := (separable_iff T hT).mpr hd
  Invariants.ind k E 1

include hψ in
/-- The excess rank over the constant line is the branch multiplicity in
the derivative divisor. -/
theorem branchInd_rank :
    Module.finrank ℂ (Invariants.FT ψ (branchInd T hT hd)) =
      Module.finrank ℂ (Invariants.FT ψ (trivialObject k)) +
        (LaurentSeries.derivative k T).order.toNat := by
  letI := (separable_iff T hT).mpr hd
  let b : (Extension T hT)ˣ := Units.mk0 (LaurentSeries.derivative k T) hd
  let φ : LocalAddCharData (Extension T hT) := dt k ψ hψ
  have ht : traceAddCharData k⸨X⸩ E (dt k ψ hψ) = scaleAddCharData E φ b :=
    trace_dt k (residuePsi k ψ) (residuePsi_ne_one k ψ hψ) T hT hd
  have ho : unitOrder E b = (LaurentSeries.derivative k T).order :=
    WithTop.coe_eq_coe.mp ((ord_coe_eq_unitOrder E b).symm.trans (WittPolar.ord_laurent hd))
  rw [trivialObject_rank ψ hψ k, Invariants.Classical.rank ψ hψ]
  change Module.finrank ℂ (induced k⸨X⸩ E 1) + swan k⸨X⸩ (induced k⸨X⸩ E 1) = _
  rw [induced_finrank, ← ho]
  exact (induced_exponents k ψ hψ E (residue T hT) (trivialQuasiCharData E) φ rfl b ht).2

end
end GL3LLC.Fourier
