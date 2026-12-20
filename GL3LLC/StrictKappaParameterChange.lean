import GL3LLC.CorrectionFieldJets
import GL3LLC.ManuscriptCorrectionCharacter
import GL3LLC.MixedStrictStability
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators

namespace GL3LLC.StrictKappaParameterChange

/-!
This file separates the two ingredients in the manuscript's strict-kappa
stability argument.

* `CitedStrictParameterChange` is the small common-ambient replacement for the
  Bushnell--Henniart parameter-change and different-stability input.  It does
  not mention a correction character.
* `CommonFiniteJetPresentation` is the finite-precision bridge still needed to
  compare the two field-local correction characters.  Its factorization fields
  identify each actual `kappaBeta` with a common finite-jet functional; they do
  not identify the two kappa values with one another.

The comparison theorem at the end is consequently a genuine two-field theorem:
the fields may have different types, and are related only by F-algebra maps into
one valued ambient field.  The missing Iwahori-to-ambient and finite-jet
realization bridges are hypotheses of the interface, rather than hidden
identifications of the fields or an axiom asserting kappa stability.
-/

section FiniteCoefficientReuse

open GL3LLC.CorrectionJets

variable (K : Type*) [Field K] [CharZero K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/- This is the Worker-6 finite-jet uniqueness step, reproduced here so the
   two-field interface can cite coefficient agreement rather than kappa
   agreement. -/
theorem finite_jet_coefficient_eq_of_character_agreement
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord K (3 : K) = (e : WithTop ℤ))
    (s t : K)
    (hs : ord K s = ((-i : ℤ) : WithTop ℤ))
    (ht : ord K t = ((-i : ℤ) : WithTop ℤ))
    (hdepth : -psi.conductor <= e - i)
    (hchar : ∀ z : ResidueField K,
      psi.character (teichmuller K z * s) =
        psi.character (teichmuller K z * t)) :
    teichScaledCoefficient_three K Psi hPsi psi e i he h3 s hs hdepth =
      teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth := by
  apply teichScaledCoefficient_three_unique K Psi hPsi psi
    e i he h3 s hs hdepth
    (teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth)
  intro z
  have ht' := teichScaledCoefficient_three_spec K Psi hPsi psi
    e i he h3 t ht hdepth z
  calc
    Psi (teichScaledCoefficient_three K Psi hPsi psi e i he h3 t ht hdepth * z) =
        (psi.character (teichmuller K z * t) : Complex) := ht'
    _ = (psi.character (teichmuller K z * s) : Complex) := by
      rw [hchar z]

end FiniteCoefficientReuse

section KappaData

variable (K : Type*) [Field K] [CharZero K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- All local data used by the already constructed correction character. -/
structure KappaData where
  e : ℤ
  he : 0 < e
  h3 : ord K (3 : K) = (e : WithTop ℤ)
  pi : ringOfIntegers K
  hpi : (ValuativeRel.valuation K).IsUniformizer (pi : K)
  Psi : AddChar (ResidueField K) ℂˣ
  H : (ResidueField K)⸨X⸩
  n : ℕ
  hn : 0 < n
  hprec : ((n + 1 : ℕ) : ℤ) ≤ e
  hH : H ≠ 0
  hHord : H.order = -(n : ℤ)

noncomputable def KappaData.kappa (D : KappaData K) : Kˣ →* ℂˣ :=
  ManuscriptCorrectionCharacter.kappaBeta K D.e D.he D.h3 D.pi D.hpi D.Psi
    D.H D.n D.hn D.hprec D.hH D.hHord

end KappaData

section CitedInput

variable (F E E' A : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]

/--
The exact classical input used by the manuscript's parameter-change step, in
the strongest form available without a type for an Iwahori order.

`betaClose` records the nearby parameters in a common valued ambient field.
`sameWildDifferent` is the different-stability conclusion.  The two
uniformizer fields record the compatible-uniformizer conclusion, and
`uniformizerClose` is the valuation statement needed by the zpow and norm
quotient lemmas from `MixedStrictStability`.

No character, jet, or desired equality occurs in this structure.
-/
structure CitedStrictParameterChange where
  ι : E →ₐ[F] A
  ι' : E' →ₐ[F] A
  beta : E
  beta' : E'
  m : ℤ
  j : ℤ
  w : ℤ
  hj : 0 < j
  hmw : w < m - j
  betaClose : CongruentAtDepth (-j) (ι beta) (ι' beta')
  wildDifferentE : ℤ
  wildDifferentE' : ℤ
  sameWildDifferent : wildDifferentE = wildDifferentE'
  pi : E
  pi' : E'
  hpi : ord E pi = (1 : WithTop ℤ)
  hpi' : ord E' pi' = (1 : WithTop ℤ)
  uniformizerClose : CongruentAtDepth (m - j + 1) (ι' pi') (ι pi)

end CitedInput

section UniformizerReuse

variable (A : Type*) [Field A] [ValuativeRel A] [TopologicalSpace A]
  [IsNonarchimedeanLocalField A]

private theorem worker6_ratio_close
    (pi pi' : A) (l : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) :
    CongruentAtDepth l (pi' / pi) 1 := by
  exact MixedStrictStability.compatible_uniformizer_ratio_close
    A pi pi' l hpi hclose

private theorem worker6_zpow_close
    (pi pi' : A) (l : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hpi' : ord A pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) :
    ∀ v : ℤ, CongruentAtDepth (v + l) (pi' ^ v) (pi ^ v) := by
  intro v
  exact MixedStrictStability.compatible_uniformizer_zpow_close
    A pi pi' l hpi hpi' hclose v

private theorem worker6_mul_of_units
    (r s : ℤ) (a b : A)
    (ha : ord A a = 0) (hb : ord A b = 0)
    (hha : CongruentAtDepth r a 1)
    (hhb : CongruentAtDepth s b 1) :
    CongruentAtDepth (min r s) (a * b) 1 := by
  have ha' : CongruentAtDepth (min r s) a 1 :=
    hha.mono (min_le_left _ _)
  have hb' : CongruentAtDepth (min r s) b 1 :=
    hhb.mono (min_le_right _ _)
  have h := CongruentAtDepth.mul
    (a := a) (b := 1) (x := b) (y := 1)
    (ha := by simpa [ha]) (hy := by simp) ha' hb'
  simpa using h

private theorem worker6_norm_quotient_depth
    (pi pi' q q' npi npi' : A) (l w : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hpi' : ord A pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi)
    (hq : CongruentAtDepth w q 1)
    (hq' : CongruentAtDepth w q' 1)
    (hq0 : ord A q = 0) (hq'0 : ord A q' = 0)
    (hfactor : npi' / npi = (q' / q) * (pi' / pi) ^ (3 : ℤ)) :
    CongruentAtDepth (min l w) (npi' / npi) 1 := by
  exact MixedStrictStability.norm_quotient_depth_of_factorization
    A pi pi' q q' npi npi' l w hpi hpi' hclose hq hq' hq0 hq'0 hfactor

/- These wrappers make the reused Worker-6 facts visible at the two-field
   boundary.  They are proved by the existing one-field valuation lemmas. -/
theorem ambient_uniformizer_ratio_close
    (pi pi' : A) (l : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) :
    CongruentAtDepth l (pi' / pi) 1 := by
  exact worker6_ratio_close A pi pi' l hpi hclose

theorem ambient_uniformizer_zpow_close
    (pi pi' : A) (l : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hpi' : ord A pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi) (v : ℤ) :
    CongruentAtDepth (v + l) (pi' ^ v) (pi ^ v) := by
  exact worker6_zpow_close A pi pi' l hpi hpi' hclose v

theorem ambient_norm_quotient_depth
    (pi pi' q q' npi npi' : A) (l w : ℤ)
    (hpi : ord A pi = (1 : WithTop ℤ))
    (hpi' : ord A pi' = (1 : WithTop ℤ))
    (hclose : CongruentAtDepth (l + 1) pi' pi)
    (hq : CongruentAtDepth w q 1)
    (hq' : CongruentAtDepth w q' 1)
    (hq0 : ord A q = 0) (hq'0 : ord A q' = 0)
    (hfactor : npi' / npi = (q' / q) * (pi' / pi) ^ (3 : ℤ)) :
    CongruentAtDepth (min l w) (npi' / npi) 1 := by
  exact worker6_norm_quotient_depth A pi pi' q q' npi npi' l w
    hpi hpi' hclose hq hq' hq0 hq'0 hfactor

end UniformizerReuse

section FiniteJetInterface

variable (F E E' A J : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]
  [Monoid J]

/--
The smallest finite-precision interface needed to compare the two actual
correction characters.  `jet` and `jet'` are the two field-local finite jets;
`jetClose` says that equal ambient truncated units have equal jets; and the two
factorization fields connect the actual `kappaBeta` maps to a common finite
functional.  This structure does not contain the desired equality.
-/
structure CommonFiniteJetPresentation
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E') where
  jet : Eˣ → J
  jet' : E'ˣ → J
  functional : J →* ℂˣ
  factor : ∀ u : Eˣ, KappaData.kappa E D u = functional (jet u)
  factor' : ∀ u : E'ˣ, KappaData.kappa E' D' u = functional (jet' u)
  sameDepth : D.n = D'.n
  jetClose : ∀ (u : Eˣ) (u' : E'ˣ),
    CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E')) →
      jet u = jet' u'

end FiniteJetInterface

section MatchedEvaluation

variable (F E E' A J : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]
  [Monoid J]

/-- A matched degree-≤2 evaluation, including the two field-local depths. -/
structure MatchedDegreeTwoEvaluation
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (P : CommonFiniteJetPresentation F E E' A J C D D') where
  f : Polynomial F
  degree : f.natDegree ≤ 2
  x : E
  x' : E'
  x_eq : x = Polynomial.aeval C.beta f
  x'_eq : x' = Polynomial.aeval C.beta' f
  hval : ((C.j : ℤ) : WithTop ℤ) ≤ ord E x
  hval' : ((C.j : ℤ) : WithTop ℤ) ≤ ord E' x'
  u : Eˣ
  u' : E'ˣ
  u_eq : (u : E) = 1 + x
  u'_eq : (u' : E') = 1 + x'
  unitClose :
    CongruentAtDepth ((D.n + 1 : ℕ) : ℤ)
      (C.ι (u : E)) (C.ι' (u' : E'))

end MatchedEvaluation

section Comparison

variable (F E E' A J : Type*)
  [Field F] [Field E] [Field E'] [Field A]
  [CharZero F] [CharZero E] [CharZero E'] [CharZero A]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Algebra F E] [Algebra F E'] [Algebra F A]
  [Monoid J]

/--
The comparison argument for a matched degree-≤2 polynomial evaluation.

The polynomial and the valuation conditions are stated explicitly, as in the
manuscript.  The common-ambient input is exactly the final finite congruence of
the two units.  Equality is derived by factoring both actual `kappaBeta` maps
through the common finite jet; it is not a field of the interface.
-/
theorem kappaBeta_eq_of_matched_degree_two
    (C : CitedStrictParameterChange F E E' A)
    (D : KappaData E) (D' : KappaData E')
    (P : CommonFiniteJetPresentation F E E' A J C D D')
    (M : MatchedDegreeTwoEvaluation F E E' A J C D D' P) :
    KappaData.kappa E D M.u = KappaData.kappa E' D' M.u' := by
  have hj := P.jetClose M.u M.u' M.unitClose
  rw [P.factor M.u, P.factor' M.u', hj]

end Comparison

end GL3LLC.StrictKappaParameterChange
