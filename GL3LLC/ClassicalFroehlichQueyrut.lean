import LanglandsFirstMainLemma.Lamprecht.Formula
import Mathlib.RingTheory.Trace.Basic

/-!
# The classical Fröhlich–Queyrut formula

This file records the finite-order specialization of Fröhlich–Queyrut,
as stated in D. Prasad, *On an extension of a theorem of Tunnell*,
Compositio Mathematica 94 (1994), Theorem 2.2, pp. 21–22:
https://www.numdam.org/article/CM_1994__94_1_19_0.pdf .

Prasad's §2 explicitly uses Langlands's normalization, with self-dual
additive Haar measure, and cites Fröhlich–Queyrut, Inventiones Mathematicae
20 (1973), Theorem 3. The cited original theorem was not independently
inspected. The same formula is displayed in Prasad–Ramakrishnan,
*Symplectic root numbers of two-dimensional Galois representations:
an interpretation*, Theorem 1.3, p. 4:
https://www.math.iitb.ac.in/~dprasad/lift.pdf .

For finite-order characters, `deltaFinite` realizes this root-number
normalization as an actual finite local constant. Quantification over its admissible denominator merely
uses its proved denominator independence. No cubic induction or Gaussian
comparison is asserted here.
-/

namespace GL3LLC.ClassicalFroehlichQueyrut

open LanglandsFirstMainLemma

/-- **Classical external input.** Fröhlich–Queyrut for a finite-order
character of a separable quadratic local extension, trivial on the base
field. Both additive characters and the trace compatibility are explicit.
The right side evaluates the character at an actual nonzero trace-zero
field element. -/
axiom deltaFinite_eq_character_trace_zero
    (F T : Type*) [Field F] [Field T]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
    [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
    [Algebra.IsSeparable F T]
    (hdeg : Module.finrank F T = 2) (h2 : (2 : F) ≠ 0)
    (eta : LocalQuasiCharData T)
    (hfinite : ∃ N : ℕ, 0 < N ∧ ∀ u : Tˣ, eta.character u ^ N = 1)
    (hbase : ∀ u : Fˣ,
      eta.character (Units.map (algebraMap F T).toMonoidHom u) = 1)
    (psiF : LocalAddCharData F) (psiT : LocalAddCharData T)
    (htrace : ∀ x : T, psiT.character x = psiF.character (Algebra.trace F T x))
    (z : Tˣ) (hz : Algebra.trace F T (z : T) = 0)
    (Gamma : AdmissibleGamma T eta psiT) :
    deltaFinite eta psiT Gamma = (eta.character z : ℂ)

end GL3LLC.ClassicalFroehlichQueyrut
