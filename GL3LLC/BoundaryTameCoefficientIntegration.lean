import GL3LLC.TameNormCoefficient

/-!
# Boundary adapter for the tame norm coefficient estimate

`TameNormCoefficient` proves the manuscript ceiling estimate in the valued
field's `WithTop ℤ` model.  `BoundaryTameDescent` stores the same estimate in
natural-valued data.  This file supplies only the conversion between those
two presentations.  The valuation-model equivalences are explicit
hypotheses; no local-field valuation theorem is hidden in the adapter.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryTameCoefficientIntegration

open GL3LLC.TameNormCoefficient

section

variable {N K L I : Type*} [Field N] [Field K] [Field L]
  [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra N K] [Algebra N L] [Fintype I]

/-- A concrete natural-valued presentation of the two field valuations. -/
structure NatValuationModel where
  valM : K → ℕ
  valN : N → ℕ
  valM_spec : ∀ (x : K) (j : ℕ),
    ((j : ℤ) : WithTop ℤ) ≤ ord K x ↔ j ≤ valM x
  valN_spec : ∀ (z : N) (n : ℕ),
    ((n : ℤ) : WithTop ℤ) ≤ ord N z ↔ n ≤ valN z

/-- Convert Worker 25's valued-field coefficient theorem into the boundary
natural-valued coefficient interface. -/
def normCoefficientData_of_classical_tame_input
    (D : ClassicalTameConjugateInput N K L I)
    (V : NatValuationModel (N := N) (K := K)) :
    BoundaryTameDescent.NormCoefficientData K N := by
  refine boundaryNormCoefficientData_of_bound D.degree D.e D.e_pos
    D.coefficient V.valM V.valN ?_
  intro i x j hi hj
  apply (V.valN_spec (D.coefficient i x) _).mp
  apply classicalTame_coefficient_bound_nat D x j
    ((V.valM_spec x j).mpr hj) i hi

theorem normCoefficientData_of_classical_tame_input_bound
    (D : ClassicalTameConjugateInput N K L I)
    (V : NatValuationModel (N := N) (K := K))
    (i : ℕ) (x : K) (j : ℕ) (hi : i ≤ D.degree)
    (hj : j ≤ V.valM x) :
    (i * j + D.e - 1) / D.e ≤
      V.valN (D.coefficient i x) := by
  exact (normCoefficientData_of_classical_tame_input D V).coefficient_bound
    i x j hi hj

end

end GL3LLC.BoundaryTameCoefficientIntegration
