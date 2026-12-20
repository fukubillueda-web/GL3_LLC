import GL3LLC.StrictCompatibleUniformizerDepth
import GL3LLC.StrictIwahoriOrderRealization

namespace GL3LLC.StrictIwahoriValuationCompletion

open LanglandsFirstMainLemma
open GL3LLC.StrictIwahoriOrderRealization
open GL3LLC.StrictCompatibleUniformizerDepth

/-- The common-order compatible-uniformizer congruence with the manuscript's
coefficient-depth arithmetic discharged from valuations. The only order
realization input left is LeftEmbeddingLatticeCompatibility; the root input
is the already-separated principal-root correction datum. -/
theorem corrected_uniformizer_change_mem_of_valuation
    (F E E' A : Type*)
    [Field F] [Field E] [Field E'] [Ring A]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Algebra F E'] [Algebra F A]
    (C : CitedCommonOrderData F E E' A)
    (H : LeftEmbeddingLatticeCompatibility F E E' A C)
    (hm : ¬ (3 : ℤ) ∣ C.m)
    (a0 a1 a2 : F) (piE : E)
    (hram : ramificationIndex F E = 3)
    (hbeta : ord E C.beta = (((-C.m : ℤ)) : WithTop ℤ))
    (hpi : ord E piE = ((1 : ℤ) : WithTop ℤ))
    (hvalue : quadraticEval F E a0 a1 a2 C.beta = piE)
    (l : ℤ) (hl : l = C.m - C.j)
    (R : PrincipalRootOrderInput F E E' A C
      (compatibleUniformizerPolynomialOfValuation
        F E E' A C H hm a0 a1 a2 piE hram hbeta hpi hvalue) l) :
    C.rightEmbedding R.pi' -
        quadraticEval F A a0 a1 a2 (C.leftEmbedding C.beta) ∈
      C.order.P (l + 1) := by
  let f0 : CompatibleUniformizerPolynomial F E E' A C :=
    compatibleUniformizerPolynomialOfValuation
      F E E' A C H hm a0 a1 a2 piE hram hbeta hpi hvalue
  have h :=
    corrected_uniformizer_change_mem C f0 l hl
      (show PrincipalRootOrderInput F E E' A C f0 l from R)
  simpa [f0, compatibleUniformizerPolynomialOfValuation] using h

end GL3LLC.StrictIwahoriValuationCompletion
