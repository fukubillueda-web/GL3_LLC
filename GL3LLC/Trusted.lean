import GL3LLC.Core
import LanglandsFirstMainLemma.LocalField.ResidueField
import LanglandsFirstMainLemma.LocalField.Lattices
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Trusted external mathematics

This file is the only place in the project where future `axiom` declarations
for classical external results are permitted.

The Section 17 pass deliberately introduces no such axioms: its finite-set,
well-founded-conductor, twist-transport, and minimality arguments are proved
directly in Lean.  Later passes may place genuinely external inputs here (for
example local converse, established type theory, or local Fourier theorems),
but target GL3 comparison theorems themselves must not be axiomatized.
-/

namespace GL3LLC

open LanglandsFirstMainLemma

/-- **Classical input (Serre, *Local Fields*, Part I, Ch. II, §5,
Theorem 4, together with Ch. II, §4, Proposition 8 on the Teichmüller
section).**
For a mixed-characteristic local field with normalized valuation
`ord_K(3)=e>0`, Teichmüller addition differs from addition by a multiple of
`3`; equivalently the error lies in `𝔭_K^e`.

This is only the standard coefficient-ring/Teichmüller fact.  No GL3
correction-character statement is included in this axiom. -/
axiom teichmuller_add_error_mem_lattice_three
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (x y : ResidueField K) :
    (teichmuller K (x + y) : K) -
        ((teichmuller K x : K) + (teichmuller K y : K)) ∈
      lattice K e

end GL3LLC


namespace GL3LLC

open LanglandsFirstMainLemma

/-- **Classical input (Serre, *Local Fields*, Part I, Ch. II, §5,
Theorem 4; the multiplicative residue-field section is Ch. II, §4,
Proposition 8).**
If a mixed-characteristic local field has `ord_K(3)=e`, then below depth
`e` its valuation ring is the equal-characteristic truncated DVR: after
choosing a uniformizer `pi`, reduction modulo `pi^N` is canonically
described by residue-field Teichmüller coefficients and powers of `pi`.
The equivalence below records precisely the coordinate convention used in
Section 13: Teichmüller representatives go to constant power series and the
chosen uniformizer goes to `X`.

The source decomposition is precise: Serre, Ch. II, §5, Theorem 4 gives the
unique coefficient-ring map `W(k) → A` and the free `W(k)`-module/Eisenstein
description; Ch. II, §4, Proposition 8 gives the multiplicative Teichmüller
section; and Ch. II, §4, Proposition 5 gives the convergent representative
expansion in a uniformizer.  Truncating that expansion at `N ≤ e` gives the
displayed quotient equivalence, with constants sent to `C z` and the chosen
uniformizer sent to `X`.  The axiom records only this cited truncated-DVR
corollary, not a correction character, stationary phase, or GL3 comparison
statement. -/
axiom truncated_teichmuller_uniformizer_equiv_three
    (K : Type*) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (e : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (N : ℕ) (hNpos : 0 < N) (hN : (N : ℤ) ≤ e)
    (pi : ringOfIntegers K)
    (hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)) :
    ∃ phi :
        (ringOfIntegers K ⧸
            IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) ≃+*
          (PowerSeries (ResidueField K) ⧸
            Ideal.span {(PowerSeries.X : PowerSeries (ResidueField K)) ^ N}),
      (∀ z : ResidueField K,
        phi (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N)
          (teichmuller K z)) =
          Ideal.Quotient.mk
            (Ideal.span {(PowerSeries.X : PowerSeries (ResidueField K)) ^ N})
            (PowerSeries.C z)) ∧
      phi (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ringOfIntegers K) ^ N) pi) =
        Ideal.Quotient.mk
          (Ideal.span {(PowerSeries.X : PowerSeries (ResidueField K)) ^ N})
          PowerSeries.X

end GL3LLC
