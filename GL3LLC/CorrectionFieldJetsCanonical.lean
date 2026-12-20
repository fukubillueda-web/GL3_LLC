import GL3LLC.CorrectionFieldJets
import GL3LLC.ResidualCharThree

open LanglandsFirstMainLemma

namespace GL3LLC.CorrectionFieldJets

open GL3LLC.CorrectionJets
open GL3LLC.ResidualCharThree

/-! The canonical residue-character case has no extra cross-field
compatibility hypothesis: the residue-field equivalence is induced by the
algebra map, hence preserves the prime-field (`ZMod 3`) scalars.  The
finite-field trace transport theorem then proves the compatibility used by
the finite-jet construction. -/

theorem canonicalResidueCharacterCompatibility_of_cubic_totally_ramified
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharF : CharP (ResidueField F) 3)
    (hcharE : CharP (ResidueField E) 3)
    (psi0 : FiniteAddChar (ZMod 3)) :
    ∀ z : ResidueField F,
      absoluteTraceAddCharThreeUnits (ResidueField E) psi0
          ((residueFieldEquiv_of_cubic_totally_ramified F E hdegree
            (by
              have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
              rw [hdegree, hres, mul_one] at hfund
              omega)) z) =
        absoluteTraceAddCharThreeUnits (ResidueField F) psi0 z := by
  letI : CharP (ResidueField F) 3 := hcharF
  letI : CharP (ResidueField E) 3 := hcharE
  letI : Fintype (ResidueField F) := residueFieldFintype F
  letI : Fintype (ResidueField E) := residueFieldFintype E
  letI : Algebra (ZMod 3) (ResidueField F) := ZMod.algebra _ 3
  letI : Algebra (ZMod 3) (ResidueField E) := ZMod.algebra _ 3
  let hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  let ι := residueFieldEquiv_of_cubic_totally_ramified F E hdegree hram
  have hι : ∀ a : ZMod 3,
      ι (algebraMap (ZMod 3) (ResidueField F) a) =
        algebraMap (ZMod 3) (ResidueField E) a := by
    have hhom :
        ι.toRingHom.comp (algebraMap (ZMod 3) (ResidueField F)) =
          (algebraMap (ZMod 3) (ResidueField E)) := by
      exact RingHom.ext_zmod _ _
    intro a
    exact congrArg (fun f : ZMod 3 →+* ResidueField E => f a) hhom
  intro z
  simpa [ι] using absoluteTraceAddCharThreeUnits_map_of_ringEquiv
    (k := ResidueField F) (l := ResidueField E) ι hι psi0 z

/-! The exact conductor forces the finite additive jet obtained from a
Teichmüller-scaled local character to be nontrivial.  This is the small
field-to-residue bridge needed before using the coefficient as `D₀`. -/

theorem teichScaledAddChar_ne_one_of_exact_conductor
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (psi : LocalAddCharData K) (s : K)
    (horder : ord K s = (((-psi.conductor - 1 : ℤ)) : WithTop ℤ))
    (hadd : ∀ x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1) :
    teichScaledAddChar K psi s hadd ≠ 1 := by
  obtain ⟨x, hxord, hψx⟩ := psi.isConductor.exists_ord_eq_predecessor
  have hs0 : s ≠ 0 := (ord_ne_top_iff K).1 (by rw [horder]; simp)
  let z : K := x / s
  have hzord : ord K z = 0 := by
    dsimp [z]
    rw [ord_div, hxord, horder]
    norm_num
  have hz : z ∈ lattice K 0 := by
    rw [mem_lattice, hzord]
    exact le_rfl
  have hdiff :
      (teichmuller K (reduce K z hz) : K) - z ∈ lattice K 1 := by
    let zint : ringOfIntegers K :=
      ⟨z, (mem_lattice_zero_iff K).1 hz⟩
    apply (residueMap_eq_residueMap_iff K
      (teichmuller K (reduce K z hz)) zint).1
    simp [reduce, zint]
  have hsMem : s ∈ lattice K (-psi.conductor - 1) := by
    rw [mem_lattice, horder]
  have hprod :
      ((teichmuller K (reduce K z hz) : K) - z) * s ∈
        lattice K (-psi.conductor) := by
    have hp := mul_mem_lattice K hdiff hsMem
    have he : (1 : ℤ) + (-psi.conductor - 1) = -psi.conductor := by omega
    rw [he] at hp
    exact hp
  have htrivialProd :
      psi.character
        (((teichmuller K (reduce K z hz) : K) - z) * s) = 1 :=
    (psi.isConductor.trivialOnLattice_iff.mpr (by rfl)) _ hprod
  intro htrivial
  have hteich :
      (psi.character ((teichmuller K (reduce K z hz) : K) * s) : Complex) = 1 := by
    have hzvalue := congrArg (fun φ : FiniteAddChar (ResidueField K) =>
      φ (reduce K z hz)) htrivial
    simpa [teichScaledAddChar_apply] using hzvalue
  have hsplit := ContinuousAddChar.map_add_eq_mul psi.character
    (((teichmuller K (reduce K z hz) : K) - z) * s) (z * s)
  have harg :
      (teichmuller K (reduce K z hz) : K) * s =
        ((teichmuller K (reduce K z hz) : K) - z) * s + z * s := by
    ring
  rw [harg, hsplit, htrivialProd, one_mul] at hteich
  have hzmul : z * s = x := by
    dsimp [z]
    field_simp [hs0]
  rw [hzmul] at hteich
  apply hψx
  apply Units.ext
  simpa using hteich

theorem teichScaledCoefficient_ne_zero_of_exact_conductor
    (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (Psi : FiniteAddChar (ResidueField K)) (hPsi : Psi ≠ 1)
    (psi : LocalAddCharData K) (s : K)
    (horder : ord K s = (((-psi.conductor - 1 : ℤ)) : WithTop ℤ))
    (hadd : ∀ x y : ResidueField K,
      psi.character
        (((teichmuller K (x + y) : K) -
          ((teichmuller K x : K) + (teichmuller K y : K))) * s) = 1) :
    teichScaledCoefficient K Psi hPsi psi s hadd ≠ 0 := by
  letI := residueFieldFintype K
  apply finiteAddCharCoefficient_ne_zero Psi hPsi
  exact teichScaledAddChar_ne_one_of_exact_conductor K psi s horder hadd

/-!
The depth-zero extension jet is not an additional coefficient choice.  Once
the residue character and the additive character are fixed, it is the
coefficient produced by `extensionJetCoefficient`.  This corollary keeps the
nonvanishing and base/extension residue-character compatibility hypotheses
explicit, while removing the redundant evaluation certificate from the
manuscript finite-jet interface.
-/

theorem actualManuscriptFiniteJets_of_canonical_extension_jet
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
      ord E (sE i) = (((-(w + (i.1 : ℤ)) : ℤ) : ℤ) : WithTop ℤ))
    (hPsiCompat : ∀ z : ResidueField F,
      PsiE ((residueFieldEquiv_of_cubic_totally_ramified
        F E hdegree (by
          have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
          rw [hdegree, hres, mul_one] at hfund
          omega)) z) = PsiF z) :
    ∃ (Wc Dc : Fin (R + 1) → ResidueField E),
      Wc ⟨0, Nat.zero_lt_succ R⟩ = 1 ∧
      Dc ⟨0, Nat.zero_lt_succ R⟩ =
        extensionJetCoefficient E PsiE hPsiE psiE e w 0 he
          (ord_three_in_cubic_totally_ramified F E e h3F (by
            have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
            rw [hdegree, hres, mul_one] at hfund
            omega)) hcondE (by omega)
          (sE ⟨0, Nat.zero_lt_succ R⟩)
          (hsE ⟨0, Nat.zero_lt_succ R⟩) ∧
      extensionJetCoefficient E PsiE hPsiE psiE e w 0 he
          (ord_three_in_cubic_totally_ramified F E e h3F (by
            have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
            rw [hdegree, hres, mul_one] at hfund
            omega)) hcondE (by omega)
          (sE ⟨0, Nat.zero_lt_succ R⟩)
          (hsE ⟨0, Nat.zero_lt_succ R⟩) ≠ 0 ∧
      (∀ i : Fin (R + 1), ∀ z : ResidueField F,
        PsiE (Wc i *
          (residueFieldEquiv_of_cubic_totally_ramified F E hdegree (by
            have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
            rw [hdegree, hres, mul_one] at hfund
            omega)) z) =
          (psiF.character ((teichmuller F z : F) * sF i) : Complex)) ∧
      (∀ i : Fin (R + 1), ∀ z : ResidueField E,
        PsiE (Dc i * z) =
          (psiE.character ((teichmuller E z : E) * sE i) : Complex)) := by
  let hram : ramificationIndex F E = 3 := by
    have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
    rw [hdegree, hres, mul_one] at hfund
    omega
  let h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ) :=
    ord_three_in_cubic_totally_ramified F E e h3F hram
  let D0 : ResidueField E :=
    extensionJetCoefficient E PsiE hPsiE psiE e w 0 he h3E hcondE
      (by omega) (sE ⟨0, Nat.zero_lt_succ R⟩)
      (hsE ⟨0, Nat.zero_lt_succ R⟩)
  have hD0 : D0 ≠ 0 := by
    apply teichScaledCoefficient_ne_zero_of_exact_conductor E PsiE hPsiE psiE
      (sE ⟨0, Nat.zero_lt_succ R⟩)
    · rw [hcondE]
      simpa using hsE ⟨0, Nat.zero_lt_succ R⟩
  have hD0eval : ∀ z : ResidueField E,
      PsiE (D0 * z) =
        (psiE.character
          ((teichmuller E z : E) * sE ⟨0, Nat.zero_lt_succ R⟩) : Complex) := by
    intro z
    exact extensionJetCoefficient_spec E PsiE hPsiE psiE e w 0 he h3E
      hcondE (by omega) (sE ⟨0, Nat.zero_lt_succ R⟩)
      (hsE ⟨0, Nat.zero_lt_succ R⟩) z
  have hmain := actualManuscriptFiniteJets_of_cubic F E hdegree hres e he h3F
    w R hR PsiF hPsiF psiF hcondF hnormF PsiE hPsiE psiE hcondE sF hsF hsF0
    sE hsE D0 hD0 hD0eval hPsiCompat
  simpa [D0, h3E, hram] using hmain

/-! The preceding theorem keeps the residue-character compatibility visible for
an arbitrary pair of finite additive characters.  In the manuscript's
canonical normalization the two characters are the absolute-trace pulls of a
single character of `ZMod 3`; the compatibility is then a proved consequence
of the residue-field ring equivalence, rather than another finite-jet input.
The local normalization `hnormF` and the two nontriviality hypotheses remain
explicit because they concern the chosen local additive characters, not just
the residue-field equivalence. -/
def CanonicalAbsoluteTraceJetConclusion
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Fintype (ResidueField F)] [Fintype (ResidueField E)]
    [CharP (ResidueField F) 3] [CharP (ResidueField E) 3]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (w : ℤ) (R : Nat) (hR : ((R + 1 : Nat) : ℤ) ≤ e)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiF : absoluteTraceAddCharThree (ResidueField F) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = w - 1)
    (sF : Fin (R + 1) → F)
    (sE : Fin (R + 1) → E)
    (hsE : ∀ i : Fin (R + 1),
      ord E (sE i) = (((-(w + (i.1 : ℤ)) : ℤ) : ℤ) : WithTop ℤ)) : Prop :=
  ∃ (Wc Dc : Fin (R + 1) → ResidueField E),
    Wc ⟨0, Nat.zero_lt_succ R⟩ = 1 ∧
    Dc ⟨0, Nat.zero_lt_succ R⟩ =
      extensionJetCoefficient E
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE psiE e w 0 he
        (ord_three_in_cubic_totally_ramified F E e h3F (by
          have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
          rw [hdegree, hres, mul_one] at hfund
          omega)) hcondE (by omega)
        (sE ⟨0, Nat.zero_lt_succ R⟩)
        (hsE ⟨0, Nat.zero_lt_succ R⟩) ∧
    extensionJetCoefficient E
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE psiE e w 0 he
        (ord_three_in_cubic_totally_ramified F E e h3F (by
          have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
          rw [hdegree, hres, mul_one] at hfund
          omega)) hcondE (by omega)
        (sE ⟨0, Nat.zero_lt_succ R⟩)
        (hsE ⟨0, Nat.zero_lt_succ R⟩) ≠ 0 ∧
    (∀ i : Fin (R + 1), ∀ z : ResidueField F,
      absoluteTraceAddCharThree (ResidueField E) psi0 (Wc i *
        (residueFieldEquiv_of_cubic_totally_ramified F E hdegree (by
          have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
          rw [hdegree, hres, mul_one] at hfund
          omega)) z) =
        (psiF.character ((teichmuller F z : F) * sF i) : Complex)) ∧
    (∀ i : Fin (R + 1), ∀ z : ResidueField E,
      absoluteTraceAddCharThree (ResidueField E) psi0 (Dc i * z) =
        (psiE.character ((teichmuller E z : E) * sE i) : Complex))

theorem actualManuscriptFiniteJets_of_absolute_trace_characters
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [Fintype (ResidueField F)] [Fintype (ResidueField E)]
    [CharP (ResidueField F) 3] [CharP (ResidueField E) 3]
    (hdegree : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (w : ℤ) (R : Nat) (hR : ((R + 1 : Nat) : ℤ) ≤ e)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiF : absoluteTraceAddCharThree (ResidueField F) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : Complex) =
        absoluteTraceAddCharThree (ResidueField F) psi0 z)
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = w - 1)
    (sF : Fin (R + 1) → F)
    (hsF : ∀ i : Fin (R + 1),
      ord F (sF i) = (((-(i.1 : ℤ)) : ℤ) : WithTop ℤ))
    (hsF0 : sF ⟨0, Nat.zero_lt_succ R⟩ = 1)
    (sE : Fin (R + 1) → E)
    (hsE : ∀ i : Fin (R + 1),
      ord E (sE i) = (((-(w + (i.1 : ℤ)) : ℤ) : ℤ) : WithTop ℤ)) :
    CanonicalAbsoluteTraceJetConclusion F E hdegree hres e he h3F w R hR
      psi0 hPsiF psiF hcondF hPsiE psiE hcondE sF sE hsE := by
  unfold CanonicalAbsoluteTraceJetConclusion
  apply actualManuscriptFiniteJets_of_canonical_extension_jet
    F E hdegree hres e he h3F w R hR
    (absoluteTraceAddCharThree (ResidueField F) psi0) hPsiF psiF hcondF
    hnormF (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE psiE
    hcondE sF hsF hsF0 sE hsE
  intro z
  have hcompat := canonicalResidueCharacterCompatibility_of_cubic_totally_ramified
    F E hdegree hres inferInstance inferInstance psi0 z
  exact congrArg (fun u : ℂˣ => (u : ℂ)) hcompat

end GL3LLC.CorrectionFieldJets
