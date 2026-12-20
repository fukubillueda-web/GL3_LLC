import GL3LLC.CorrectionJets
import LanglandsFirstMainLemma.LocalField.Extension
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.CorrectionFieldJets

open GL3LLC.CorrectionJets

/-- Base-field additive jet: the manuscript condition i+1 <= e, together
with conductor ideal p_F, kills the characteristic-three Teichmuller
addition error after scaling by an element of order -i. -/
theorem baseJet_additivity
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (psiF : LocalAddCharData F)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (hcond : psiF.conductor = -1)
    (hi : i + 1 <= e)
    (s : F) (hs : ord F s = ((-i : ℤ) : WithTop ℤ)) :
    forall x y : ResidueField F,
      psiF.character
        (((teichmuller F (x + y) : F) -
          ((teichmuller F x : F) + (teichmuller F y : F))) * s) = 1 := by
  apply teichScaled_additivity_mixed_char_three
    F psiF e i he h3 s hs
  rw [hcond]
  omega

/-- Extension-field additive jet: in a totally ramified cubic situation
ord_E(3)=3e and conductor ideal p_E^(1-w).  The manuscript precision
i+1 <= e is more than enough to kill the Teichmuller addition error after
scaling by order -(w+i). -/
theorem extensionJet_additivity
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (e w i : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (hcond : psiE.conductor = w - 1)
    (hi : i + 1 <= e)
    (s : E) (hs : ord E s = ((-(w + i) : ℤ) : WithTop ℤ)) :
    forall x y : ResidueField E,
      psiE.character
        (((teichmuller E (x + y) : E) -
          ((teichmuller E x : E) + (teichmuller E y : E))) * s) = 1 := by
  apply teichScaled_additivity_mixed_char_three
    E psiE (3 * e) (w + i) (by omega) h3 s hs
  rw [hcond]
  omega

/-- The actual base-field coefficient W_i exists uniquely once the fixed
residue character Psi_F is chosen.  No additive-map hypothesis remains. -/
noncomputable def baseJetCoefficient
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psiF : LocalAddCharData F)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (hcond : psiF.conductor = -1)
    (hi : i + 1 <= e)
    (s : F) (hs : ord F s = ((-i : ℤ) : WithTop ℤ)) :
    ResidueField F :=
  teichScaledCoefficient F PsiF hPsiF psiF s
    (baseJet_additivity F psiF e i he h3 hcond hi s hs)

theorem baseJetCoefficient_spec
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psiF : LocalAddCharData F)
    (e i : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (hcond : psiF.conductor = -1)
    (hi : i + 1 <= e)
    (s : F) (hs : ord F s = ((-i : ℤ) : WithTop ℤ))
    (z : ResidueField F) :
    PsiF (baseJetCoefficient F PsiF hPsiF psiF
      e i he h3 hcond hi s hs * z) =
      (psiF.character ((teichmuller F z : F) * s) : Complex) := by
  unfold baseJetCoefficient
  exact teichScaledCoefficient_spec F PsiF hPsiF psiF s
    (baseJet_additivity F psiF e i he h3 hcond hi s hs) z

/-- The actual extension-field coefficient D_i exists uniquely under the
corresponding conductor data. -/
noncomputable def extensionJetCoefficient
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiE : LocalAddCharData E)
    (e w i : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (hcond : psiE.conductor = w - 1)
    (hi : i + 1 <= e)
    (s : E) (hs : ord E s = ((-(w + i) : ℤ) : WithTop ℤ)) :
    ResidueField E :=
  teichScaledCoefficient E PsiE hPsiE psiE s
    (extensionJet_additivity E psiE e w i he h3 hcond hi s hs)

theorem extensionJetCoefficient_spec
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiE : LocalAddCharData E)
    (e w i : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (hcond : psiE.conductor = w - 1)
    (hi : i + 1 <= e)
    (s : E) (hs : ord E s = ((-(w + i) : ℤ) : WithTop ℤ))
    (z : ResidueField E) :
    PsiE (extensionJetCoefficient E PsiE hPsiE psiE
      e w i he h3 hcond hi s hs * z) =
      (psiE.character ((teichmuller E z : E) * s) : Complex) := by
  unfold extensionJetCoefficient
  exact teichScaledCoefficient_spec E PsiE hPsiE psiE s
    (extensionJet_additivity E psiE e w i he h3 hcond hi s hs) z

/-- The residue normalization of psi_F forces W_0=1.  This isolates exactly
the input used in the manuscript: the restriction of psi_F to O_F is the
fixed residue character. -/
theorem baseJetCoefficient_zero_eq_one
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psiF : LocalAddCharData F)
    (e : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (hcond : psiF.conductor = -1)
    (hnorm : forall z : ResidueField F,
      (psiF.character (teichmuller F z : F) : Complex) = PsiF z) :
    baseJetCoefficient F PsiF hPsiF psiF e 0 he h3 hcond
        (by omega) 1 (by simp) = 1 := by
  unfold baseJetCoefficient
  apply teichScaledCoefficient_unique F PsiF hPsiF psiF 1
    (baseJet_additivity F psiF e 0 he h3 hcond (by omega) 1 (by simp))
  intro z
  simpa using (hnorm z).symm

/-- Once the earlier quadratic-constant calculation identifies the depth-w
trace character with D_0, uniqueness of the additive jet forces the
coefficient constructed here to be precisely D_0.  Thus Section 13 does not
silently assume the identification. -/
theorem extensionJetCoefficient_eq_of_evaluation
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiE : LocalAddCharData E)
    (e w i : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (hcond : psiE.conductor = w - 1)
    (hi : i + 1 <= e)
    (s : E) (hs : ord E s = ((-(w + i) : ℤ) : WithTop ℤ))
    (D : ResidueField E)
    (hD : forall z : ResidueField E,
      PsiE (D * z) =
        (psiE.character ((teichmuller E z : E) * s) : Complex)) :
    extensionJetCoefficient E PsiE hPsiE psiE
      e w i he h3 hcond hi s hs = D := by
  unfold extensionJetCoefficient
  exact teichScaledCoefficient_unique E PsiE hPsiE psiE s
    (extensionJet_additivity E psiE e w i he h3 hcond hi s hs) D hD

/-- In a totally ramified cubic extension, the order of 3 upstairs is three
times its base-field order.  This discharges the valuation hypothesis used
for the D_i construction from standard local-field ramification theory. -/
theorem ord_three_in_cubic_totally_ramified
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (e : ℤ)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (hram : ramificationIndex F E = 3) :
    ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ) := by
  have h := ord_algebraMap F E (3 : F)
  have hmap : algebraMap F E (3 : F) = (3 : E) := by rw [map_ofNat]
  rw [hmap, hram, h3F] at h
  calc
    ord E (3 : E) = 3 • (e : WithTop ℤ) := h
    _ = ((3 * e : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul]
      norm_num

/-- A degree-three extension with ramification index three has residue degree
one.  Thus the two residue fields in the manuscript are canonically
isomorphic. -/
theorem residueDegree_one_of_cubic_totally_ramified
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) :
    residueDegree F E = 1 := by
  have h := finrank_eq_ramificationIndex_mul_residueDegree F E
  rw [hdeg, hram] at h
  omega

/-- The canonical residue map in a totally ramified cubic extension is an
isomorphism.  This justifies the manuscript's common notation k for the
residue fields of F and E. -/
noncomputable def residueFieldEquiv_of_cubic_totally_ramified
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) :
    ResidueField F ≃+* ResidueField E := by
  have hres : residueDegree F E = 1 :=
    residueDegree_one_of_cubic_totally_ramified F E hdeg hram
  have hfin :
      Module.finrank (ResidueField F) (ResidueField E) = 1 := by
    rw [← residueDegree_eq_finrank_residueField F E]
    exact hres
  letI : Module.Free (ResidueField F) (ResidueField E) :=
    Module.Free.of_divisionRing (ResidueField F) (ResidueField E)
  exact RingEquiv.ofBijective (extensionResidueMap F E)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin)

/- The finite jets in the manuscript are not independent coefficients: they
   are the unique residue-field coefficients of the actual additive
   characters at the required orders.  This bridge makes that construction
   explicit in a totally ramified cubic extension. -/
theorem actualManuscriptFiniteJets_of_cubic
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (w : ℤ)
    (R : Nat) (hR : ((R + 1 : Nat) : ℤ) ≤ e)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : Complex) = PsiF z)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = w - 1)
    (sF : Fin (R + 1) → F)
    (hsF : ∀ i : Fin (R + 1),
      ord F (sF i) = (((-(i.1 : ℤ)) : ℤ) : WithTop ℤ))
    (hsF0 : sF ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (sE : Fin (R + 1) → E)
    (hsE : ∀ i : Fin (R + 1),
      ord E (sE i) = (((-(w + (i.1 : ℤ)) : ℤ) : WithTop ℤ)))
    (D0 : ResidueField E)
    (hD0 : D0 ≠ 0)
    (hD0eval : ∀ z : ResidueField E,
      PsiE (D0 * z) =
        (psiE.character
          ((teichmuller E z : E) * sE ⟨0, Nat.zero_lt_succ R⟩) : Complex))
    (hPsiCompat : ∀ z : ResidueField F,
      PsiE ((residueFieldEquiv_of_cubic_totally_ramified
        F E hdegree (by
          have hram : ramificationIndex F E = 3 := by
            have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
            rw [hdegree, hres, mul_one] at hfund
            omega
          exact hram)) z) = PsiF z) :
    ∃ (Wc Dc : Fin (R + 1) → ResidueField E),
      Wc ⟨0, Nat.zero_lt_succ R⟩ = 1 ∧
      Dc ⟨0, Nat.zero_lt_succ R⟩ = D0 ∧
      D0 ≠ 0 ∧
      (∀ i : Fin (R + 1), ∀ z : ResidueField F,
        PsiE (Wc i *
          (residueFieldEquiv_of_cubic_totally_ramified F E hdegree (by
            have hram : ramificationIndex F E = 3 := by
              have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
              rw [hdegree, hres, mul_one] at hfund
              omega
            exact hram)) z) =
          (psiF.character ((teichmuller F z : F) * sF i) : Complex)) ∧
      (∀ i : Fin (R + 1), ∀ z : ResidueField E,
        PsiE (Dc i * z) =
          (psiE.character ((teichmuller E z : E) * sE i) : Complex)) := by
  have hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  have h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ) :=
    ord_three_in_cubic_totally_ramified F E e h3F hram
  let ι := residueFieldEquiv_of_cubic_totally_ramified F E hdegree hram
  let Wc : Fin (R + 1) → ResidueField E := fun i =>
    ι (baseJetCoefficient F PsiF hPsiF psiF e i.1 he h3F hcondF
      (by omega) (sF i) (hsF i))
  let Dc : Fin (R + 1) → ResidueField E := fun i =>
    extensionJetCoefficient E PsiE hPsiE psiE e w i.1 he h3E hcondE
      (by omega) (sE i) (hsE i)
  have hW0 : Wc ⟨0, Nat.zero_lt_succ R⟩ = 1 := by
    have h0 := baseJetCoefficient_zero_eq_one F PsiF hPsiF psiF e he h3F
      hcondF hnormF
    have h0' := congrArg ι h0
    have hsF0' : sF (0 : Fin (R + 1)) = 1 := by
      exact hsF0
    convert h0' using 1 <;> simp [Wc, hsF0']
  have hDc0 : Dc ⟨0, Nat.zero_lt_succ R⟩ = D0 := by
    have h0 := extensionJetCoefficient_eq_of_evaluation E PsiE hPsiE psiE
      e w 0 he h3E hcondE (by omega) (sE ⟨0, Nat.zero_lt_succ R⟩)
      (hsE ⟨0, Nat.zero_lt_succ R⟩) D0 hD0eval
    simpa [Dc] using h0
  refine ⟨Wc, Dc, hW0, hDc0, hD0, ?_, ?_⟩
  · intro i z
    have hspec := baseJetCoefficient_spec F PsiF hPsiF psiF e i.1 he h3F
      hcondF (by omega) (sF i) (hsF i) z
    have hcompat : PsiE (ι z) = PsiF z := by
      simpa [ι] using hPsiCompat z
    have hcompat' : PsiE (ι
        (baseJetCoefficient F PsiF hPsiF psiF e i.1 he h3F hcondF
          (by omega) (sF i) (hsF i) * z)) =
        PsiF (baseJetCoefficient F PsiF hPsiF psiF e i.1 he h3F hcondF
          (by omega) (sF i) (hsF i) * z) := by
      simpa [ι] using hPsiCompat
        (baseJetCoefficient F PsiF hPsiF psiF e i.1 he h3F hcondF
          (by omega) (sF i) (hsF i) * z)
    change PsiE (ι
        (baseJetCoefficient F PsiF hPsiF psiF e i.1 he h3F hcondF
          (by omega) (sF i) (hsF i)) * ι z) = _
    rw [← ι.map_mul, hcompat']
    exact hspec
  · intro i z
    exact extensionJetCoefficient_spec E PsiE hPsiE psiE e w i.1 he h3E
      hcondE (by omega) (sE i) (hsE i) z

end GL3LLC.CorrectionFieldJets
