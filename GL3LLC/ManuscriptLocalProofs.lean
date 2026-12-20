import GL3LLC.ManuscriptAudit

/-!
# Alternative proofs for the local and simple-type arguments

* Lemma 2.9, line 363. The Gaussian and the representative of the
  inverse Swan class are both compared explicitly.
* Proposition 5.3, line 631. The initial simple character and the entire
  extended type are kept throughout.
* Lemma 6.1, line 745. The two inductions are made separately, first
  on the principal group, then on the full extended group.
* Theorem 8.4, line 1168. Irreducibility precedes conductor calculations.
  The central values precede the dependence on the complex variable.

The Heisenberg theorem and multiplicity-one input are named separately
below. The other classical inputs come from the imported audit.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.ManuscriptLocalProofs

open LocalWeil MonomialInduction CubicInductionConstant ArtinTraceCharacter
open EpsilonPower CubicStationaryArithmetic


section DeepComparison

open AutomorphicCubic CubicWeil CubicDeepStationary CubicComparison
open GodementJacquet CubicIwahoriBasis Section17Supercuspidal IwahoriDeterminantPhase
open CompactInducedLine Section17ClassicalDepth

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [IsTopologicalRing F] [IsModuleTopology F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)

include hchar hβ htype hψ hind hp in
set_option maxHeartbeats 1400000 in
/-- Theorem 8.4 (L1168). Use Proposition 5.4 before making any twists,
compare the two central values by Lemma 8.2 and Theorem 6.3, and restore
s by eq:epsilon-exponent. -/
theorem deep (w : ℕ) (hdeep : 3*w < m)
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (hξ : ∀ u : Eˣ, u ∈ unitFiltration E ((m + 1 - w) / 2) →
      ξ u = (traceAddCharData F E ψ).character
        (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) :
    IsMultiplicativeConductor E ξ (m - w + 1) ∧
    Matches F E ψ m ξ ρ (sigma F E ξ) := by
  have hw := CubicWildDifferent.w_pos F E hdeg hres hchar w pi hpi hderiv
  have hψE := CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi hderiv ψ hψ
  have hc := inducing_conductor F E hdeg hres hchar m w (by omega) pi hpi hderiv
    ψ hψ ξ β hβ hξ
  let ξ₀ : LocalQuasiCharData E := ⟨ξ,m-w+1,hc⟩
  have hswξ : ξ₀.conductor - 1 + w = m := by change m-w+1-1+w = m; omega
  obtain ⟨hi,hs,hwild⟩ := ManuscriptLocalAudit.cubic_induction F E hdeg hres hchar
    w pi hpi hderiv ξ₀ (by change w < 2 * (m-w+1-1); omega) (hswξ ▸ hp)
  have hδ : QuasiCharTrivialOnUnitFiltration F (discriminantDet F E) 1 := by
    rw [discriminantDet_eq_discriminantCharacter F E hchar hres pi hpi]
    exact discriminant_trivial_on_principal F E hdeg hres hchar w pi hpi hderiv ψ hψ
  let δ := canonicalLocalQuasiCharData F (discriminantDet F E)
  have ht : δ.conductor - 1 = 0 := Nat.sub_eq_zero_of_le (δ.isConductor.minimal 1 hδ)
  have hs₀ : swan F (induced F E ξ) = m := hs.trans hswξ
  have hsσ : swan F (sigma F E ξ) = m := by
    have he := distinct_break_twist F (induced F E ξ) (smooth_induced F E ξ) hi δ
      (by rw [hs₀,ht,mul_zero]; omega)
    rw [hs₀,ht,mul_zero,max_eq_left (Nat.zero_le _)] at he
    exact he
  have hiσ : LocalWeil.Irreducible F (sigma F E ξ) := irreducible_twist F _ _ hi
  have hwσ : irreducibleOnWildInertia F (sigma F E ξ) := irreducible_wild_twist F _ hwild _
  have hd := finrank_sigma F E hdeg ξ
  have haσ : artinConductor F (sigma F E ξ) = m+3 := by
    have hs' := hsσ
    rw [swan_of_irreducible F _ hiσ (by omega),hd] at hs'
    omega
  have hρ := adapted_supercuspidal F E hdeg hres pi hpi m (by omega) hp ψ hψ hchar β hβ ξ I χ htype ρ hind
  have hπ := model_swan F E hdeg hres pi hpi ψ hψ m (by omega) β hβ ξ I χ htype ρ hind hρ hchar hp
  refine ⟨hc,hd,smooth_sigma F E ξ,hiσ,hwσ,haσ,hsσ,hρ,hπ,determinant_sigma F E hdeg ξ,?_,?_⟩
  · intro t v
    have he : Units.map (algebraMap F (Mat F)).toMonoidHom t =
        embUnit F E hdeg hres pi hpi (Units.map (algebraMap F E).toMonoidHom t) := by
      apply Units.ext
      rw [embUnit_val]
      exact (AlgHom.commutes (emb F E hdeg hres pi hpi) (t : F)).symm
    rw [he]
    exact central_character F E hdeg hres pi hpi ψ m β ξ I χ htype ρ hind t v

  · intro ν
    let T := MonomialInduction.twist (sigma F E ξ) (lift F ν.character)
    let P := GodementJacquet.twist F ρ ν.character
    let d := ν.conductor - 1
    let r := S m d
    have hne : m ≠ 3*d := fun e => hp ⟨d,e⟩
    have hsm := smooth_twist F _ ν.character (smooth_sigma F E ξ)
    have hit := irreducible_twist F _ (lift F ν.character) hiσ
    have hst : swan F T = r := by
      have ht' := distinct_break_twist F _ (smooth_sigma F E ξ) hiσ ν (by
        rw [hsσ,hd]; exact hne)
      rw [hsσ,hd] at ht'
      exact ht'
    have hat : artinConductor F T = r+3 := by
      unfold T
      have he := hst
      rw [swan_of_irreducible F _ hit (by rw [finrank_twist,hd]; decide),
        finrank_twist,hd] at he
      have hr : m ≤ r := le_max_left _ _
      omega
    obtain ⟨_,c,θ,x,hc',hq,hl,hθ,hcond,hx,hlo,hhi⟩ :=
      exists_deep_central_formulas F E hdeg hres hchar m w hw hdeep hp pi hpi hderiv
        ψ hψ ξ β hβ hξ ν
    obtain ⟨hps,hpl,hph⟩ := automorphic_factors F E hdeg hres pi hpi ψ hψ m (by omega) β hβ ξ I χ
      htype ρ hind hρ ν c ⟨hc',hl⟩ x hx hchar hp
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma E θ (traceAddCharData F E ψ)) :=
      AdmissibleGamma.exists_admissible
    have hh : LocalWeil.epsilon F T ψ (1/2) = GodementJacquet.epsilon F P ψ (1/2) := by
      have hr : m ≤ r := le_max_left _ _
      unfold T P
      rw [epsilon_twist F E hres w r (by omega) ψ hψE ξ ν.character θ
        hθ hcond Γ, power_half,mul_one]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨u,hu,hgu⟩ := hhi hlt
        obtain ⟨v,hv,hgv⟩ := hph hlt
        have huv : v = u := Units.ext (hv.trans hu.symm)
        subst v
        obtain ⟨ΓF⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
        rw [hgu Γ ΓF,hgv ΓF,lineEpsilon_cube F ψ hψ ν (by unfold d at hlt; omega) ΓF,
          power_half,mul_one]
      · rw [hlo hlt Γ,hpl hlt,power_half,mul_one]
    refine ⟨hsm,hit,irreducible_wild_twist F _ hwσ _,hat,hst,hps,?_⟩
    rw [epsilon_half,GodementJacquet.epsilon,power_half,mul_one] at hh
    intro s
    change LocalWeil.epsilon F T ψ s = GodementJacquet.epsilon F P ψ s
    rw [ManuscriptLocalAudit.epsilon_exponent F T hsm
      (inertiaFixed_eq_bot F T hit (by rw [finrank_twist,hd]; decide)) ψ hψ,
      GodementJacquet.epsilon,hh,hst,hps]

end DeepComparison


open AutomorphicCubic GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open IwahoriUnits IwahoriPlane IwahoriDeterminantPhase Section17Supercuspidal
open Section17ClassicalDepth CompactInducedLine CompactLineCriterion ClassicalIntertwining

noncomputable section

section Heisenberg

variable {G : Type} [Group G] (H P : Subgroup G) (hHP : H ≤ P) (θ : H →* ℂˣ)

/-- The irreducible representation of the principal group containing θ
has squared degree [P:H] and is unique up to equivalence. -/
def Heisenberg : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (η : Representation ℂ P W),
    η.IsIrreducible → Occurs η (H.subgroupOf P) (AmbientType.restrict H P hHP θ) →
    (Module.finrank ℂ W)^2 = H.relIndex P ∧
    ∀ {T : Type} [AddCommGroup T] [Module ℂ T] (τ : Representation ℂ P T),
      τ.IsIrreducible → Occurs τ (H.subgroupOf P) (AmbientType.restrict H P hHP θ) →
      ∃ e : W ≃ₗ[ℂ] T, ∀ g w, e (η g w) = τ g (e w)

end Heisenberg

section Minimal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m) (hm : 0 < m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)

abbrev principal := principalProduct F A.E A.degree A.res A.pi A.uniformizer
  ((m+1)/2) (Nat.div_pos (Nat.succ_le_succ hm) (by decide))

abbrev extended := extendedGroup F A.E A.degree A.res A.pi A.uniformizer m hm

theorem simple_le_principal : A.H ≤ principal A hm := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact ⟨t,u,U_antitone F _ _ (by omega) hu,rfl⟩

theorem principal_le_extended : principal A hm ≤ extended A hm := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact ⟨t.val,u,hu,rfl⟩

/-- Bushnell–Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, (5.1.1). The minimal-element formulas in Bushnell, *Effective
local Langlands correspondence*, §§3.1–3.2 identify the groups and simple
character. Occurrence makes an irreducible representation smooth here
because the kernel of θ contains the open subgroup U^(m+1). -/
axiom BK_heisenberg (hmin : A.Minimal) (hs : A.IsSimple ψ) (hc : ψ.conductor = -1) :
    Heisenberg A.H (principal A hm) (simple_le_principal A hm) A.θ

/-- The multiplicity-one part of the simple type theorem in the maximal
field case. Bushnell, *Effective local Langlands correspondence*, §4.3
Classification Theorem (2), §§9.2–9.3, and Bushnell–Henniart,
*Explicit local Jacquet-Langlands correspondence, the non-dyadic wild case*, §2.4, proof of the
Proposition, p.16 of arXiv:1709.09609. Here the residue quotient is GL₁,
so its cuspidal factor is a character. -/
axiom principal_type (hmin : A.Minimal) (hs : A.IsSimple ψ) (hc : ψ.conductor = -1)
    (hρ : IsSupercuspidal ρ) (ho : Occurs ρ A.H A.θ)
    (η : Representation ℂ (principal A hm) (weightSpace ρ A.H A.θ))
    (ha : ∀ t v, (η t v).val = ρ t.val v.val) : η.IsIrreducible

include hψ in
theorem trivial_deep (hs : A.IsSimple ψ) (g : Group3 F)
    (hg : g ∈ U F ((m : ℤ) + 1) (by omega)) :
    ∃ hg' : g ∈ A.H, A.θ ⟨g,hg'⟩ = 1 := by
  have hu : g ∈ U F ((m / 2 + 1 : ℕ) : ℤ) (by omega) :=
    U_antitone F _ _ (by omega) hg
  refine ⟨deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m hu, ?_⟩
  rw [hs g hu]
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  have hb : InIwahoriPower F (-(m : ℤ)) (A.embed A.β) :=
    (emb_mem_iff F A.E A.degree A.res A.pi A.uniformizer _ _).mpr
      ((mem_lattice A.E).mpr A.order.ge)
  exact lattice_antitone F (by omega)
    (IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hb
      ((mem_U F ((m : ℤ)+1) (by omega) g).mp hg)))

include hψ in
/-- The function supported on the original extended group with a prescribed
nonzero value at one is fixed by the required deep layer. This works for
every inducing extension with the stated scalar action. -/
theorem fixed_from_extension (hs : A.IsSimple ψ)
    {W : Type} [AddCommGroup W] [Module ℂ W] (Λ : Representation ℂ (extended A hm) W)
    (ha : ∀ (g : A.H) (w : W), Λ (Subgroup.inclusion
      ((simple_le_principal A hm).trans (principal_le_extended A hm)) g) w = (A.θ g : ℂ) • w)
    (hi : VectorInduction.IsInduced _ Λ ρ) (w : W) (hw : w ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U F ((m : ℤ)+1) (by omega), ρ g v = v := by
  obtain ⟨e,he⟩ := hi
  let f := VectorInduction.includeOne _ Λ w
  refine ⟨e.symm f, ?_, ?_⟩
  · intro h
    apply hw
    apply VectorInduction.includeOne_injective _ Λ
    rw [map_zero]
    exact (e.apply_symm_apply f).symm.trans (by rw [h,map_zero])
  · intro g hg
    obtain ⟨hg',hz⟩ := trivial_deep A hm ψ hψ hs g hg
    let t : A.H := ⟨g,hg'⟩
    let j := Subgroup.inclusion ((simple_le_principal A hm).trans
      (principal_le_extended A hm)) t
    have hj : Λ j w = w := by
      rw [show Λ j w = _ from ha t w, show A.θ t = 1 from hz, Units.val_one, one_smul]
    apply e.injective
    rw [he,e.apply_symm_apply]
    exact (VectorInduction.includeOne_comm _ Λ j w).symm.trans
      (congrArg (VectorInduction.includeOne _ Λ) hj)


open Section17ClassicalSimpleTypes Section17StratumConjugation

/-- The only possible ramification indices divide the degree, which divides
three. Index one is incompatible with the displayed Swan formula. -/
theorem minimal_ramification (D : SimpleTypeData F ρ ψ.character)
    (hsw : swanConductor F ρ = m) (hp : ¬ 3 ∣ m) :
    ramificationIndex F D.E = 3 ∧ Module.finrank F D.E = 3 ∧
      residueDegree F D.E = 1 ∧ D.n = m := by
  have hf := finrank_eq_ramificationIndex_mul_residueDegree F D.E
  have he3 : ramificationIndex F D.E ∣ 3 :=
    dvd_trans ⟨residueDegree F D.E,hf⟩ D.degree_dvd_three
  have hs := D.swan_formula
  rw [hsw] at hs
  have he : ramificationIndex F D.E = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp he3 with he|he
    · exact False.elim (hp ⟨D.n,by simpa only [he,mul_one] using hs⟩)
    · exact he
  rw [he] at hs hf
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp D.degree_dvd_three with hd|hd
  · omega
  exact ⟨he,hd,by omega,by omega⟩

include hψ in
private theorem original_stratum (hρ : IsSupercuspidal ρ)
    (hsw : swanConductor F ρ = m) (hp : ¬ 3 ∣ m) :
    ∃ D : CubicParameter F m, D.Minimal ∧ D.IsSimple ψ ∧ Occurs ρ D.H D.θ := by
  obtain ⟨D⟩ := exists_simple_type_data F ρ hρ ψ.character (hψ ▸ ψ.isConductor)
  obtain ⟨he,hd,hr,hn⟩ := minimal_ramification ψ ρ D hsw hp
  obtain ⟨p,hp'⟩ := exists_ord_eq D.E 1
  let π : ringOfIntegers D.E := ⟨p,(mem_lattice_zero_iff D.E).mp
    (by rw [mem_lattice,hp']; simp)⟩
  have hu : (ValuativeRel.valuation D.E).IsUniformizer (π : D.E) :=
    (ord_eq_one_iff_isUniformizer D.E p).mp hp'
  obtain ⟨T,hT,hi,hc⟩ := CubicEmbeddingConjugacy.exists_conjugator F D.E hd hr π hu
    (conjugatedEmbedding F D.changeOfBasis D.emb)
    (conjugatedEmbedding_radical F D.changeOfBasis D.emb (D.ramified_radical he))
  obtain ⟨v,hv,hact⟩ := D.ramified_occurrence he
  obtain ⟨hw,hw'⟩ := standardize_occurring_iwahori_eigenvector F _
    ψ.character D.changeOfBasis (D.emb D.beta) ρ v hv hact
  let B := emb F D.E hd hr π hu D.beta
  let r : ℤ := ((D.n/2+1 : ℕ) : ℤ)
  obtain ⟨hw₁,hw₂⟩ := standardize_occurring_iwahori_eigenvector F r ψ.character T
    (T.val * B * (T⁻¹).val) ρ _ hw (by
      intro g hg
      have hmem : InIwahoriPower F r (g.val-1) := by
        have hx := IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hT hg) hi
        simpa [mul_sub,sub_mul,mul_assoc] using hx
      unfold B
      rw [hc,conjugatedEmbedding_apply]
      exact hw' _ hmem)
  rw [show (T⁻¹).val * (T.val * B * (T⁻¹).val) * T.val = B by simp [mul_assoc]] at hw₂
  obtain ⟨θ,hθ,ho⟩ := CubicParameter.occurs_simple_of_deep F ρ ψ hψ D.E hd hr π hu
    D.n D.beta D.beta_order hρ _ hw₁ hw₂
  rw [← hn] at hp ⊢
  let C : CubicParameter F D.n :=
    { E := D.E,degree := hd,res := hr,pi := π,uniformizer := hu,
      β := D.beta,order := D.beta_order,θ := θ }
  exact ⟨C,C.minimal hp,hθ,ho⟩


include hψ in
/-- Proposition 5.3, on the unadjusted simple stratum. The inducing
representation acts on the actual θ-space. Its restriction to J¹ is the
Heisenberg representation. The fixed vector comes from compact induction
on this extended type before any choice of inducing character. -/
theorem minimal_cubic_types (hρ : IsSupercuspidal ρ) (hsw : swanConductor F ρ = m)
    (hp : ¬ 3 ∣ m) :
    (∃ A : CubicParameter F m, A.Minimal ∧ A.IsSimple ψ ∧ Occurs ρ A.H A.θ ∧
      ∃ Λ : Representation ℂ (extended A hm) (weightSpace ρ A.H A.θ),
        (∀ g v, (Λ g v).val = ρ g.val v.val) ∧ Λ.IsIrreducible ∧
        Representation.IsIrreducible (Λ.comp (Subgroup.inclusion (principal_le_extended A hm))) ∧
        (Module.finrank ℂ (weightSpace ρ A.H A.θ))^2 = A.H.relIndex (principal A hm) ∧
        VectorInduction.IsInduced _ Λ ρ) ∧
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U F ((m : ℤ)+1) (by omega), ρ g v = v := by
  obtain ⟨D,hmin,hs,ho⟩ := original_stratum ψ hψ ρ hρ hsw hp
  obtain ⟨Λ,ha,hΛ,hi⟩ := simple_type_space F D.E D.degree D.res D.pi D.uniformizer m
    hm hp ψ hψ D.β D.order D.θ hs ((m+1)/2) (by omega) rfl ρ hρ ho
  let η := Λ.comp (Subgroup.inclusion (principal_le_extended D hm))
  have hirr := principal_type D hm ψ ρ hmin hs hψ hρ ho η (fun g v => ha _ v)
  have he (g : D.H) (w : weightSpace ρ D.H D.θ) :
      Λ (Subgroup.inclusion ((simple_le_principal D hm).trans (principal_le_extended D hm)) g)
        w = (D.θ g : ℂ) • w := by
    apply Subtype.ext
    exact (ha _ w).trans (w.property g)
  obtain ⟨v,hv,hv'⟩ := ho
  let w : weightSpace ρ D.H D.θ := ⟨v,hv'⟩
  have hw : w ≠ 0 := fun heq => hv (congrArg Subtype.val heq)
  have hd := (BK_heisenberg D hm ψ hmin hs hψ η hirr
    ⟨w,hw,fun k => he ⟨k.val.val,k.property⟩ w⟩).1
  exact ⟨⟨D,hmin,hs,⟨v,hv,hv'⟩,Λ,ha,hΛ,hirr,hd,hi⟩,
    fixed_from_extension D hm ψ hψ ρ hs Λ he hi w hw⟩

end Minimal


section Congruence

open CubicResidueData CubicTwistResidue ResidualCharThree
open FiniteGaloisRepresentations StationaryNormalizedCubicLocalConstant

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : irreducibleOnWildInertia F V)
  (hd : Module.finrank ℂ V = 3) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π:F))

/-- Henniart's quadratic Gaussian at order ν for an element of valuation v.
The odd v+ν case scales the variable by π^j, j = -(v+ν+1)/2. -/
def henniartGaussian (a : Fˣ) (v ν : ℤ) : ℂ :=
  letI := residueFieldFintype F
  let j := -(v+ν+1)/2
  if (v+ν)%2 = 0 then 1 else
    (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ * ∑ z : ResidueField F,
      (ψ.character ((a:F) * ((π:F)^j)^2 * (teichmuller F z:F)^2 / 2) : ℂ)

/-- The literal absolute-trace sum in Lemma 2.9. -/
def traceGaussian (S : ℕ) (u : ringOfIntegers F) : ℂ :=
  letI := residueFieldFintype F
  if Even S then
    (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ * ∑ z : ResidueField F,
      Complex.exp (2 * Real.pi * Complex.I *
        (absoluteTraceThree (ResidueField F) (residueMap F u * z^2 / 2)).val / 3)
  else 1

omit [CharP (ResidueField F) 3] in
include hψ in
theorem gaussian_order (a : Fˣ) (S : ℕ) :
    henniartGaussian F ψ π a (-(S : ℤ)) ψ.conductor =
      ManuscriptLocalAudit.g F ψ π S a := by
  rw [henniartGaussian,hψ,ManuscriptLocalAudit.g]
  by_cases he : Even S
  · rw [if_neg (by obtain ⟨j,hj⟩ := he; omega), if_pos he]
    have hj : -(-(S : ℤ) + -1 + 1) / 2 = ((S/2 : ℕ) : ℤ) := by omega
    rw [hj,zpow_natCast,← pow_mul,show S/2*2 = S by obtain ⟨j,hj⟩ := he; omega]
  · rw [if_pos (by have := Nat.not_even_iff_odd.mp he; obtain ⟨j,hj⟩ := this; omega),
      if_neg he]

include hψ in
theorem gaussian_trace (hn : NormalizedPsi F ψ) (a : Fˣ) (S : ℕ)
    (ha : ord F (a : F) = ((-(S:ℤ)) : WithTop ℤ)) :
    henniartGaussian F ψ π a (-(S : ℤ)) ψ.conductor =
      traceGaussian F S (leadingUnit F π hπ S (a:F) ha) := by
  letI := residueFieldFintype F
  rw [gaussian_order F ψ hψ,ManuscriptLocalAudit.g,traceGaussian]
  split
  · congr 1
    apply Finset.sum_congr rfl
    intro z _
    let u := leadingUnit F π hπ S (a:F) ha * (teichmuller F z)^2
    have hu : (a:F) * (π:F)^S * (teichmuller F z:F)^2 - (u:F) ∈ lattice F 1 := by
      rw [show (u:F) = (a:F) * (π:F)^S * (teichmuller F z:F)^2 by rfl,sub_self]
      exact (lattice F 1).zero_mem
    rw [IwahoriGradedTrace.half_phase F ψ hψ (ringChar.eq _ 3) _ u hu,
      basePsi_eq_standard F ψ hψ hn,absoluteTraceAddCharThree_apply,standardPsi0_apply]
    simp only [u,map_mul,map_pow,residueMap_teichmuller]
  · rfl

omit [CharP (ResidueField F) 3] in
theorem leading_same (S : ℕ) (a b : Fˣ)
    (ha : ord F (a : F) = ((-(S:ℤ)) : WithTop ℤ))
    (hb : ord F (b : F) = ((-(S:ℤ)) : WithTop ℤ))
    (he : a / b ∈ unitFiltration F 1) :
    residueMap F (leadingUnit F π hπ S (a:F) ha) =
      residueMap F (leadingUnit F π hπ S (b:F) hb) := by
  apply (residueMap_eq_residueMap_iff F _ _).mpr
  have hu := (mem_unitFiltration_succ_iff_sub_mem_lattice F 0 (a / b)).mp he
  let u := leadingUnit F π hπ S (b:F) hb
  have hz : (u:F) ∈ lattice F 0 := (mem_lattice_zero_iff F).mpr u.property
  have hm := mul_mem_lattice F hu hz
  rw [add_zero,Units.val_div_eq_div_val] at hm
  change (a:F) * (π:F)^S - (b:F) * (π:F)^S ∈ lattice F 1
  rwa [show (u:F) = (b:F) * (π:F)^S from rfl,sub_mul,one_mul,
    ← mul_assoc,div_mul_cancel₀ _ b.ne_zero] at hm


include hs hw hd hψ hπ in
/-- Henniart, Invent. Math. 78 (1984), §5 Cor. 2 and Rem. 4, in
Henniart's Gaussian convention. The available classical input is the
equivalent form of Bushnell–Henniart, Astérisque 254 (1999), §1.4,
Lemma 2.5(ii). We remove its auxiliary root here, separately from the
representative and additive-character comparisons. -/
theorem henniart_congruence (c : Fˣ) (hc : InverseClass F V ψ c)
    (t : W F) (ht : recMap F t = c) :
    ThreePrimary ((central F V ψ : ℂ)^3 * (determinantCharacter V t : ℂ) /
      henniartGaussian F ψ π c (-(swan F V : ℤ)) ψ.conductor) := by
  have hi : Irreducible F V := ⟨fun L hL => hw.1 L fun g _ => hL g.val,hw.2⟩
  have ho := ManuscriptLocalAudit.cubic_inverse_order F V hs hw hd ψ hψ c hc
  obtain ⟨r,hr,k,hk⟩ := ClassicalRefinement.congruence F (ringChar.eq _ 3) V hs hi hw hd
    ψ hψ c hc _ ho π hπ t ht
  rw [gaussian_order F ψ hψ]
  let G := ManuscriptLocalAudit.g F ψ π (swan F V) c
  have hg : G^4 = 1 := ManuscriptLocalAudit.g_fourth F ψ hψ π hπ _ c ho
  have h9 : (G^3)^3 = G := by
    rw [← pow_mul,show 3*3 = 9 by rfl]
    rw [show (9:ℕ) = 4 * 2 + 1 by decide,pow_succ,pow_mul,hg,one_pow,one_mul]
  change ((central F V ψ : ℂ)/(r * G^3)) ^ (3^k : ℕ) = 1 at hk
  refine ⟨k,?_⟩
  have h := congrArg (fun x : ℂ => x^3) hk
  rw [pow_right_comm,div_pow,mul_pow,hr,h9,← div_div,div_inv_eq_mul,one_pow] at h
  exact h

include hs hw hd hψ hπ in
/-- Lemma 2.9. First identify c_V by the tame multiplier. Then evaluate
the Gaussian at ν = -1 and pass from c_V to the chosen representative A.
The determinant is arbitrary on Fˣ and three-primary on principal units. -/
theorem galois_epsilon_congruence (hn : NormalizedPsi F ψ)
    (a : Fˣ) (ha : InverseClass F V ψ a) (t : W F) (ht : recMap F t = a) :
    ThreePrimary ((central F V ψ : ℂ)^3 * (determinantCharacter V t : ℂ) /
      traceGaussian F (swan F V) (leadingUnit F π hπ (swan F V) (a:F)
        (ManuscriptLocalAudit.cubic_inverse_order F V hs hw hd ψ hψ a ha))) := by
  have hi : Irreducible F V := ⟨fun L hL => hw.1 L fun g _ => hL g.val,hw.2⟩
  obtain ⟨c,hc,_⟩ := ClassicalRefinement.exists_class F (ringChar.eq _ 3) V hs hi hw hd ψ hψ
  have he := ManuscriptLocalAudit.inverse_unique F V hs ψ a c ha hc
  have hca := ManuscriptLocalAudit.cubic_inverse_order F V hs hw hd ψ hψ a ha
  have hcc := ManuscriptLocalAudit.cubic_inverse_order F V hs hw hd ψ hψ c hc
  have hg : traceGaussian F (swan F V) (leadingUnit F π hπ (swan F V) (a:F) hca) =
      traceGaussian F (swan F V) (leadingUnit F π hπ (swan F V) (c:F) hcc) := by
    simp only [traceGaussian,leading_same F π hπ _ a c hca hcc he]
  obtain ⟨s,hsc⟩ := (reciprocity F).1 c
  have h := henniart_congruence F V hs hw hd ψ hψ π hπ c hc s hsc
  rw [gaussian_trace F ψ hψ π hπ hn c _ hcc] at h
  obtain ⟨ω,hω⟩ := determinant_lift F V hs
  have hu : ThreePrimary (ω (a / c) : ℂ) := by
    obtain ⟨k,hk⟩ := CubicSourceUnits.principal_pow F (ringChar.eq _ 3) ω _ he
    exact ⟨k,by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hk⟩
  rw [hg,hω,lift_apply,ht]
  rw [hω,lift_apply,hsc] at h
  rw [map_div,Units.val_div_eq_div_val] at hu
  convert h.mul hu using 1
  rw [div_mul_eq_mul_div,mul_assoc _ (ω c : ℂ),mul_comm (ω c : ℂ),div_mul_cancel₀ _ (ω c).ne_zero]

end Congruence


section Induction

variable {G W ι : Type} [Group G] [AddCommGroup W] [Module ℂ W] [Fintype ι]
  (I : Subgroup G) (χ : I →* ℂˣ) (t : ι → G)
  (hc : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
  (hs : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)

private def delta : space I χ := ⟨coeff I χ,coeff_mem I χ⟩

private theorem delta_ne : delta I χ ≠ 0 := by
  intro h
  have he : coeff I χ 1 = 0 := congrArg (fun f : space I χ => f.val 1) h
  exact one_ne_zero ((coeff_one I χ).symm.trans he)

private theorem delta_eigen : Eigen (rep I χ) I χ (delta I χ) := by
  intro i
  apply Subtype.ext
  funext g
  exact (coeff_mul_right I χ g i).trans (mul_comm _ _)

private def evaluate : space I χ →ₗ[ℂ] (ι → ℂ) where
  toFun f z := f.val (t z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hc hs in
private theorem coset_basis :
    ∃ b : Module.Basis ι ℂ (space I χ),
      ∀ z, b z = rep I χ (t z)⁻¹ (delta I χ) := by
  classical
  let L := evaluate I χ t
  have hL : Function.Injective L := by
    intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨z,hz⟩ := hc x
    let i : I := ⟨_,hz⟩
    have he : f.val (t z) = g.val (t z) := congrFun h z
    rw [show x = i.val * t z from (inv_mul_cancel_right _ _).symm,
      f.property.1,g.property.1,he]
  have he (z : ι) : L (rep I χ (t z)⁻¹ (delta I χ)) = Pi.basisFun ℂ ι z := by
    ext w
    rw [Pi.basisFun_apply,Pi.single_apply]
    change coeff I χ (t w * (t z)⁻¹) = _
    split
    · rename_i h; rw [h,mul_inv_cancel,coeff_one]
    · rename_i h; exact coeff_of_notMem I χ (fun hm => h (hs w z hm))
  have hsurj : Function.Surjective L := by
    intro f
    refine ⟨∑ z, ((Pi.basisFun ℂ ι).repr f) z • rep I χ (t z)⁻¹ (delta I χ),?_⟩
    simp only [map_sum,map_smul,he,Module.Basis.sum_repr]
  let e := LinearEquiv.ofBijective L ⟨hL,hsurj⟩
  refine ⟨(Pi.basisFun ℂ ι).map e.symm,fun z => ?_⟩
  rw [Module.Basis.map_apply,← he]
  exact e.symm_apply_apply _

/-- The only translates intertwining the inducing character lie in I. -/
private def Separate : Prop :=
  ∀ g ∉ I, ∃ i j : I, g * i.val = j.val * g ∧ χ j ≠ χ i ∧ ∀ x : G, x * i.val * x⁻¹ ∈ I

private theorem support_one (h : Separate I χ) (f : space I χ)
    (hf : Eigen (rep I χ) I χ f) : f = f.val 1 • delta I χ := by
  apply Subtype.ext
  funext g
  change f.val g = f.val 1 * coeff I χ g
  by_cases hg : g ∈ I
  · rw [coeff_of_mem I χ hg,mul_comm]
    simpa only [mul_one] using f.property.1 ⟨g,hg⟩ 1
  · rw [coeff_of_notMem I χ hg,mul_zero]
    obtain ⟨i,j,hij,hne,_⟩ := h g hg
    have he : f.val (g*i.val) = (χ i : ℂ) * f.val g :=
      congrArg (fun x : space I χ => x.val g) (hf i)
    rw [hij,f.property.1] at he
    exact Classical.byContradiction fun hz => hne (Units.ext (mul_right_cancel₀ hz he))

include hc hs in
/-- In the Heisenberg construction every nonzero subrepresentation contains
the inducing function. Subtract a suitable translation to eliminate one
coset at a time while retaining a nonzero value at the identity. -/
private theorem induction_irreducible (h : Separate I χ) : (rep I χ).IsIrreducible := by
  classical
  rw [VectorInduction.irreducible_criterion]
  refine ⟨⟨delta I χ,0,delta_ne I χ⟩,?_⟩
  intro A ha hn
  have eliminate (s : Finset ι) : ∃ f ∈ A, f.val 1 ≠ 0 ∧
      ∀ z ∈ s, t z ∉ I → f.val (t z) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp hn
      obtain ⟨g,hg⟩ : ∃ g, v.val g ≠ 0 := by
        by_contra! h0
        exact hv' (Subtype.ext (funext h0))
      exact ⟨_,ha g v hv,by rwa [rep_apply,one_mul],by simp⟩
    | @insert z s _ ih =>
      obtain ⟨f,hf,hf1,hfz⟩ := ih
      by_cases hz : t z ∈ I
      · refine ⟨f,hf,hf1,?_⟩
        intro w hw hw'
        rcases Finset.mem_insert.mp hw with rfl|hw
        · contradiction
        exact hfz w hw hw'
      obtain ⟨i,j,hij,hne,hnorm⟩ := h _ hz
      let f' := rep I χ i.val f - (χ j : ℂ) • f
      have he (g : G) : f'.val g = f.val (g*i.val) - (χ j : ℂ) * f.val g := rfl
      refine ⟨f',A.sub_mem (ha _ _ hf) (A.smul_mem _ hf),?_,?_⟩
      · have hi : f.val i.val = (χ i : ℂ) * f.val 1 := by
          simpa only [mul_one] using f.property.1 i 1
        rw [he,one_mul,hi,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr fun h => hne (Units.ext h.symm)) hf1
      · intro w hw hw'
        rw [he]
        rcases Finset.mem_insert.mp hw with rfl|hw
        · rw [hij,f.property.1,sub_self]
        have hi := hnorm (t w)
        let k : I := ⟨_,hi⟩
        rw [show t w * i.val = k.val * t w from (inv_mul_cancel_right _ _).symm,
          f.property.1,hfz w hw hw',mul_zero,mul_zero,sub_zero]
  obtain ⟨f,hf,hf1,hfz⟩ := eliminate Finset.univ
  have he : f = f.val 1 • delta I χ := by
    apply Subtype.ext
    funext x
    change f.val x = f.val 1 * coeff I χ x
    by_cases hx : x ∈ I
    · rw [coeff_of_mem I χ hx,mul_comm]
      simpa only [mul_one] using f.property.1 ⟨x,hx⟩ 1
    obtain ⟨z,hz⟩ := hc x
    let k : I := ⟨_,hz⟩
    have hz' : t z ∉ I := fun h => hx (by simpa using I.mul_mem hz h)
    rw [coeff_of_notMem I χ hx,mul_zero,
      show x = k.val * t z from (inv_mul_cancel_right _ _).symm,
      f.property.1,hfz z (Finset.mem_univ _) hz',mul_zero]
  have hdel : delta I χ ∈ A := by
    have hm := A.smul_mem (f.val 1)⁻¹ hf
    rwa [he, show (f.val 1 • delta I χ).val 1 = f.val 1 by
      change f.val 1 * coeff I χ 1 = _; rw [coeff_one,mul_one],inv_smul_smul₀ hf1] at hm
  obtain ⟨b,hb⟩ := coset_basis I χ t hc hs
  apply top_unique
  intro v _
  rw [← b.sum_repr v]
  exact A.sum_mem (fun z _ => A.smul_mem _ (by rw [hb]; exact ha _ _ hdel))


include hc hs in
/-- Frobenius reciprocity in the direction Ind χ → Λ. The image of the
function supported on I can be any χ-eigenvector. A nonzero choice is
surjective for irreducible Λ and bijective at the index dimension. -/
theorem frobenius (Λ : Representation ℂ G W) (hirr : Λ.IsIrreducible)
    (hd : Module.finrank ℂ W = Fintype.card ι) (v : W) (hv : v ≠ 0)
    (he : Eigen Λ I χ v) : IsInduced I χ Λ := by
  classical
  obtain ⟨b,hb⟩ := coset_basis I χ t hc hs
  let A := b.constr ℂ (fun z => Λ (t z)⁻¹ v)
  have hA (z : ι) : A (b z) = Λ (t z)⁻¹ v := b.constr_basis _ _ _
  have horbit (g : G) : A (rep I χ g (delta I χ)) = Λ g v := by
    obtain ⟨z,hz⟩ := hc g⁻¹
    have hi : t z * g ∈ I := by simpa only [mul_inv_rev,inv_inv] using I.inv_mem hz
    let i : I := ⟨_,hi⟩
    rw [show g = (t z)⁻¹ * i.val from (inv_mul_cancel_left (t z) g).symm,
      map_mul (rep I χ) _ i.val,map_mul Λ _ i.val,Module.End.mul_apply,
      Module.End.mul_apply,delta_eigen I χ i,he i,map_smul,map_smul,map_smul,← hb,hA]
  have hinter (g : G) : A.comp (rep I χ g) = (Λ g).comp A := by
    apply b.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hA,hb,← Module.End.mul_apply,
      ← map_mul,horbit,map_mul,Module.End.mul_apply]
  have hn : LinearMap.range A ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨v,⟨delta I χ,?_⟩,hv⟩
    simpa only [map_one,Module.End.one_apply] using horbit 1
  have hsurj : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply (VectorInduction.irreducible_criterion Λ).mp hirr |>.2 _ _ hn
    rintro g _ ⟨f,rfl⟩
    exact ⟨_,LinearMap.congr_fun (hinter g) f⟩
  letI := Module.Finite.of_basis b
  letI : FiniteDimensional ℂ W := Module.Finite.of_surjective A hsurj
  have hdim : Module.finrank ℂ (space I χ) = Module.finrank ℂ W :=
    (Module.finrank_eq_card_basis b).trans hd.symm
  let e := LinearEquiv.ofBijective A
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj,hsurj⟩
  refine ⟨e.symm,fun g w => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (congrArg (Λ g) (e.apply_symm_apply w)).symm.trans
    (LinearMap.congr_fun (hinter g) (e.symm w)).symm

end Induction


section Line

open AmbientType

variable {G W ι : Type} [Group G] [AddCommGroup W] [Module ℂ W] [Fintype ι]
  (H K L P I J : Subgroup G) (hHL : H ≤ L) (hKL : K ≤ L) (hLP : L ≤ P)
  (hPJ : P ≤ J) (hKI : K ≤ I) (hIJ : I ≤ J)
  (θ : H →* ℂˣ) (φ : K →* ℂˣ) (χ : L →* ℂˣ)
  (Λ : Representation ℂ J W)

private theorem principal_line
    (bk : Heisenberg H P (hHL.trans hLP) θ)
    (hθ : Extends H L hHL θ χ) (hφ : Extends K L hKL φ χ)
    (hfac : ∀ x ∈ L, ∃ a : H, ∃ b : K, x = a.val * b.val)
    (ha : ∀ (a : H) (w : W), Λ (Subgroup.inclusion
      (hHL.trans (hLP.trans hPJ)) a) w = (θ a : ℂ) • w)
    (hirr : Representation.IsIrreducible (Λ.comp (Subgroup.inclusion hPJ)))
    (t : ι → P) (hc : ∀ g : P, ∃ z, (g * (t z)⁻¹).val ∈ L)
    (hs : ∀ z w, (t z * (t w)⁻¹).val ∈ L → z = w)
    (hout : Separate (L.subgroupOf P) (restrict L P hLP χ)) :
    (Module.finrank ℂ W)^2 = H.relIndex P ∧
    IsInduced (L.subgroupOf P) (restrict L P hLP χ) (Λ.comp (Subgroup.inclusion hPJ)) ∧
    ∃ v : W, v ≠ 0 ∧
      (∀ k : K, Λ (Subgroup.inclusion (hKL.trans (hLP.trans hPJ)) k) v = (φ k : ℂ) • v) ∧
      ∀ w : W, (∀ k : K, Λ (Subgroup.inclusion (hKL.trans (hLP.trans hPJ)) k) w =
        (φ k : ℂ) • w) → ∃ z : ℂ, w = z • v := by
  let η : Representation ℂ P W := Λ.comp (Subgroup.inclusion hPJ)
  let S := L.subgroupOf P
  let ξ := restrict L P hLP χ
  let τ := rep S ξ
  have hτ := induction_irreducible S ξ t hc hs hout
  letI := PlaneEigenvector.nontrivial_of_irreducible η hirr
  obtain ⟨u,hu⟩ := exists_ne (0 : W)
  obtain ⟨hd,hunique⟩ := bk η hirr ⟨u,hu,fun a => ha ⟨a.val.val,a.property⟩ u⟩
  obtain ⟨e,he⟩ := hunique τ hτ ⟨delta S ξ,delta_ne S ξ,fun a => by
    let x : H := ⟨a.val.val,a.property⟩
    let i : S := ⟨a.val,hHL x.property⟩
    have heq : ξ i = θ x := hθ x
    exact (delta_eigen S ξ i).trans (by rw [heq]; rfl)⟩
  let v := e.symm (delta S ξ)
  have hev : e v = delta S ξ := e.apply_symm_apply _
  refine ⟨hd,⟨e,he⟩,v,fun hz => delta_ne S ξ (by rw [← hev,hz,map_zero]),?_,?_⟩
  · intro k
    let i : S := ⟨Subgroup.inclusion (hKL.trans hLP) k,hKL k.property⟩
    have heq : ξ i = φ k := hφ k
    apply e.injective
    change e (η i.val v) = _
    rw [he,map_smul,hev,delta_eigen S ξ i,heq]
  · intro w hw
    have hχ (i : L) : Λ (Subgroup.inclusion (hLP.trans hPJ) i) w = (χ i : ℂ) • w := by
      obtain ⟨a,b,hab⟩ := hfac i.val i.property
      rw [show i = Subgroup.inclusion hHL a * Subgroup.inclusion hKL b from Subtype.ext hab,
        map_mul,map_mul,Module.End.mul_apply,map_mul,hθ a,hφ b,Units.val_mul]
      change Λ (Subgroup.inclusion (hHL.trans (hLP.trans hPJ)) a)
        (Λ (Subgroup.inclusion (hKL.trans (hLP.trans hPJ)) b) w) = _
      rw [hw,map_smul,ha,smul_smul,mul_comm]
    have hwe : Eigen τ S ξ (e w) := by
      intro i
      rw [← he]
      have hi : η i.val w = (ξ i : ℂ) • w := hχ ⟨i.val.val,i.property⟩
      rw [hi,map_smul]
    refine ⟨(e w).val 1,e.injective ?_⟩
    rw [map_smul,hev]
    exact support_one S ξ hout (e w) hwe

/-- Extend the stable weight line to I, use Frobenius reciprocity and
prove uniqueness among all occurring characters with this restriction. -/
private theorem stable_line
    (hirr : Λ.IsIrreducible) (hd : Module.finrank ℂ W = Fintype.card ι)
    (t : ι → J) (hc : ∀ g : J, ∃ z, (g * (t z)⁻¹).val ∈ I)
    (hs : ∀ z w, (t z * (t w)⁻¹).val ∈ I → z = w)
    (hn : ∀ g ∈ I, ∀ k ∈ K, g*k*g⁻¹ ∈ K)
    (hinv : ∀ g (hg : g ∈ I) (k : K), φ ⟨g*k.val*g⁻¹,hn _ hg _ k.property⟩ = φ k)
    (v : W) (hv : v ≠ 0)
    (he : ∀ k : K, Λ (Subgroup.inclusion (hKI.trans hIJ) k) v = (φ k : ℂ) • v)
    (hline : ∀ w : W, (∀ k : K, Λ (Subgroup.inclusion (hKI.trans hIJ) k) w =
        (φ k : ℂ) • w) → ∃ z : ℂ, w = z • v) :
    ∃ ξ : I →* ℂˣ, Extends K I hKI φ ξ ∧ Contains I J hIJ Λ ξ ∧
      IsInduced (I.subgroupOf J) (restrict I J hIJ ξ) Λ ∧
      ∀ τ, Extends K I hKI φ τ → Contains I J hIJ Λ τ → τ = ξ := by
  let j := Subgroup.inclusion hIJ
  have hstab (i : I) : ∃ z : ℂ, Λ (j i) v = z • v := by
    apply hline
    intro k
    let l : K := ⟨i.val⁻¹*k.val*i.val,by
      simpa only [inv_inv] using hn _ (I.inv_mem i.property) _ k.property⟩
    have hl : φ l = φ k := by
      simpa only [inv_inv] using hinv _ (I.inv_mem i.property) k
    have hj : Subgroup.inclusion (hKI.trans hIJ) k * j i =
        j i * Subgroup.inclusion (hKI.trans hIJ) l := by
      apply Subtype.ext
      change k.val * i.val = i.val * (i.val⁻¹*k.val*i.val)
      group
    rw [← Module.End.mul_apply,← map_mul,hj,map_mul,Module.End.mul_apply,he,hl,map_smul]
  choose z hz using hstab
  let c : I →* ℂ :=
    { toFun := z
      map_one' := by
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hz,map_one,map_one,Module.End.one_apply,one_smul]
      map_mul' := by
        intro i l
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hz,map_mul,map_mul,Module.End.mul_apply,hz,map_smul,hz,smul_smul,mul_comm] }
  let ξ := c.toHomUnits
  have hξ (i : I) : Λ (j i) v = (ξ i : ℂ) • v := hz i
  refine ⟨ξ,?_,⟨v,hv,fun i => hξ ⟨_,i.property⟩⟩,
    frobenius _ _ t hc hs Λ hirr hd v hv (fun i => hξ ⟨_,i.property⟩),?_⟩
  · intro k
    apply Units.ext
    apply smul_left_injective ℂ hv
    exact (hξ _).symm.trans (he k)
  · rintro τ hext ⟨w,hw,hw'⟩
    obtain ⟨a,ha⟩ := hline w (fun k => by
      rw [← hext k]
      exact hw' ⟨Subgroup.inclusion (hKI.trans hIJ) k,hKI k.property⟩)
    apply MonoidHom.ext
    intro i
    apply Units.ext
    apply smul_left_injective ℂ hw
    have hi : Λ (j i) w = (τ i : ℂ) • w := hw' ⟨j i,i.property⟩
    change (τ i : ℂ) • w = (ξ i : ℂ) • w
    rw [← hi,ha,map_smul,hξ,smul_comm]

end Line


section Even

open AmbientType IwahoriPlaneField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {h : ℕ} (A : CubicParameter F (2*h)) (hh : 0 < h)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : residueCharacteristic F = 3)
  (hnd : ¬ 3 ∣ h)

local notation "K₁" => planeGroup F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "J₁" => principalProduct F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "J₃" => fieldLayer F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "I₃" => evenI F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "U₃" => U F (h : ℤ) (Int.natCast_pos.mpr hh)
local notation "e₁" => MonoidHom.comp A.unitEmb (Subgroup.subtype (unitFiltration A.E 1))
local notation "N₁" => fun t : unitFiltration A.E 1 =>
  embUnit_conj_planeGroup F A.E A.degree A.res A.pi A.uniformizer h hh (Subtype.val t)
local notation "I₁" => TorusProduct.prod e₁ K₁ N₁
local notation "T₃" => planeTransversal F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "φ₃" => IwahoriQuadraticCharacter.character F A.E A.degree A.res A.pi
  A.uniformizer ψ hψ hp h hh hnd A.β A.order
local notation "l₃" => plane_le_evenI F A.E A.degree A.res A.pi A.uniformizer h hh
local notation "i₃" => evenI_le_layer F A.E A.degree A.res A.pi A.uniformizer h hh

theorem H_le_Ione : A.H ≤ I₁ := by
  rintro _ ⟨t,u,hu,rfl⟩
  refine ⟨t,u,?_,rfl⟩
  apply deep_le_plane F A.E A.degree A.res A.pi A.uniformizer h hh
  exact U_antitone F _ _ (by omega) hu

theorem K_le_Ione : K₁ ≤ I₁ := TorusProduct.le_prod _ _ _

theorem Ione_le_Jone : I₁ ≤ J₁ := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact ⟨t,u,K_le_U F _ _ _ _ hu,rfl⟩

theorem Jone_le_J : J₁ ≤ J₃ := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact ⟨t.val,u,hu,rfl⟩

theorem Ione_le_I : I₁ ≤ I₃ := by
  rintro _ ⟨t,u,hu,rfl⟩
  exact ⟨t.val,u,hu,rfl⟩

theorem Ione_factors (x : Group3 F) (hx : x ∈ I₁) :
    ∃ a : A.H, ∃ b : K₁, x = a.val * b.val := by
  obtain ⟨t,u,hu,rfl⟩ := hx
  exact ⟨⟨A.unitEmb t.val,principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer
    _ t.val t.property⟩,⟨u,hu⟩,rfl⟩

include hp in
theorem Ione_eq_inter : I₁ = I₃ ⊓ J₁ := by
  refine le_antisymm (le_inf (Ione_le_I A hh) (Ione_le_Jone A hh)) ?_
  rintro _ ⟨hi,t,u,hu,rfl⟩
  have ht : A.unitEmb t.val ∈ I₃ := field_mem_evenI F A.E A.degree A.res A.pi A.uniformizer h hh _
  have hui : u ∈ I₃ := ((I₃).mul_mem_cancel_left ht).mp hi
  exact ⟨t,u,intersection_mem_K F A.E A.degree A.res A.pi A.uniformizer hp h hh I₃
    (evenI_decomp F A.E A.degree A.res A.pi A.uniformizer h hh) _ hui hu,rfl⟩

theorem mul_I_Jone (x : Group3 F) (hx : x ∈ J₃) :
    ∃ i : I₃, ∃ u : J₁, x = i.val * u.val := by
  obtain ⟨t,u,hu,rfl⟩ := hx
  have hU : U₃ ≤ J₁ := TorusProduct.le_prod _ _ _
  exact ⟨⟨A.unitEmb t,field_mem_evenI F A.E A.degree A.res A.pi A.uniformizer h hh _⟩,
    ⟨u,hU hu⟩,rfl⟩

local notation "hHI" => H_le_Ione A hh
local notation "hKI" => K_le_Ione A hh
local notation "hIP" => Ione_le_Jone A hh
local notation "hPJ" => Jone_le_J A hh

set_option maxHeartbeats 800000 in
/-- Extend θ and the quadratic plane character together. On the intersection,
adaptedness identifies the linear residue formula and the quadratic formula.
The next positive Iwahori layer kills the quadratic correction. -/
theorem principal_extension (had : A.IsAdapted ψ) :
    ∃ χ : I₁ →* ℂˣ, Extends A.H I₁ hHI A.θ χ ∧ Extends K₁ I₁ hKI φ₃ χ := by
  let j := (e₁).codRestrict A.H (fun t => principal_mem_simple F A.E A.degree A.res A.pi
    A.uniformizer (2*h) t.val t.property)
  let θE := A.θ.comp j
  have hagree (t) (ht : e₁ t ∈ K₁) : θE t = φ₃ ⟨e₁ t,ht⟩ := by
    have hU := (embUnit_mem_planeGroup_iff F A.E A.degree A.res A.pi A.uniformizer hp
      h hh t.val).mp ht
    exact (had.2 h hh rfl _ (j t).property (K_le_U F _ _ _ _ ht)).trans
      (phase_field F A.E A.degree A.res A.pi A.uniformizer ψ hψ hp h hh A.β A.order t.val hU).symm
  obtain ⟨χ,⟨ht,hk⟩,_⟩ := TorusProduct.exists_unique e₁ K₁ N₁ φ₃ θE
    (fun t k => phase_conj_field F A.E A.degree A.res A.pi A.uniformizer ψ A.β t.val k.val)
    hagree
  refine ⟨χ,?_,hk⟩
  rintro ⟨_,t,u,hu,rfl⟩
  have hd : u ∈ U F ((h:ℤ)+1) (by omega) := U_antitone F _ _ (by omega) hu
  let k : K₁ := ⟨u,deep_le_plane F A.E A.degree A.res A.pi A.uniformizer h hh hd⟩
  let a : A.H := ⟨u,deep_le_simple F A.E A.degree A.res A.pi A.uniformizer (2*h) hu⟩
  have he : φ₃ k = A.θ a :=
    (phase_deep F A.E A.degree A.res A.pi A.uniformizer ψ hψ hp h hh A.β A.order u hd).trans
      (had.1 u hu).symm
  let x : I₁ := ⟨e₁ t,TorusProduct.mem_prod _ _ _ t⟩
  let y : I₁ := ⟨u,hKI k.property⟩
  have hx : χ x = A.θ (j t) := ht t
  have hy : χ y = A.θ a := (hk k).trans he
  change χ (x*y) = A.θ (j t * a)
  rw [map_mul,hx,hy,map_mul]


private theorem coset_index {G ι : Type} [Group G] [Fintype ι]
    (L P : Subgroup G) (t : ι → P)
    (hc : ∀ g : P, ∃ z, (g * (t z)⁻¹).val ∈ L)
    (hs : ∀ z w, (t z * (t w)⁻¹).val ∈ L → z = w) :
    L.relIndex P = Fintype.card ι := by
  have hb : Function.Bijective (fun z => (QuotientGroup.mk ((t z)⁻¹) : P ⧸ L.subgroupOf P)) := by
    constructor
    · intro z w he
      have hx := (QuotientGroup.eq (s := L.subgroupOf P) (a := (t z)⁻¹)
        (b := (t w)⁻¹)).mp he
      rw [inv_inv] at hx
      exact hs z w hx
    · intro y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨z,hz⟩ := hc g⁻¹
      refine ⟨z,Eq.symm (QuotientGroup.eq.mpr ?_)⟩
      exact hz
  rw [Subgroup.relIndex,Subgroup.index_eq_card,← Nat.card_congr (Equiv.ofBijective _ hb),
    Nat.card_eq_fintype_card]

private theorem transport_heisenberg {G : Type} [Group G] {H P R : Subgroup G}
    {θ : H →* ℂˣ} {h : H ≤ P} {h' : H ≤ R} (he : P = R)
    (bk : Heisenberg H P h θ) : Heisenberg H R h' θ := by
  subst R
  exact bk


open InvariantCubicPlane IwahoriDigits in
/-- The preimage in U^h of the distinguished line of k³/D is exactly
the intersection with U_E¹K_h. The line is the one in
InvariantCubicPlane.unique and InvariantCubicPlane.lagrangian. -/
theorem plane_inverse_image [CharP (ResidueField F) 3] (g : Group3 F) (hg : g ∈ U₃)
    (x : Fin 3 → ResidueField F)
    (hx : InIwahoriPower F ((h:ℤ)+1)
      (g.val - 1 - A.embed ((A.pi:A.E)^h) * diag F x)) :
    g ∈ I₁ ↔ (D (ResidueField F)).mkQ x ∈ InvariantCubicPlane.line (ResidueField F) := by
  rw [mkQ_mem_line_iff,mem_P]
  constructor
  · intro hgi
    have hk := intersection_mem_K F A.E A.degree A.res A.pi A.uniformizer (ringChar.eq _ 3)
      h hh I₃ (evenI_decomp F A.E A.degree A.res A.pi A.uniformizer h hh) _
      (Ione_le_I A hh hgi) hg
    obtain ⟨y,hy⟩ := (mem_K_iff_sub F _ _ _ _ g).mp hk
    have ho : ord A.E ((A.pi : A.E)^h) = ((h:ℤ):WithTop ℤ) := by
      rw [ord_pow,ord_uniformizer A.E A.uniformizer]
      simp
    have he := (exists_unique_emb_digit F A.E A.degree A.res A.pi A.uniformizer _ ho
      (g.val - 1) hg).unique hx hy
    rw [he]
    exact y.property
  · intro h
    exact hKI ((mem_K_iff_sub F _ _ _ _ g).mpr ⟨⟨x,h⟩,hx⟩)

/-- Inside J¹ the annihilator of the plane for the commutator character
is precisely the principal inducing group. -/
theorem plane_orthogonal (g : Group3 F) (hg : g ∈ J₁) :
    g ∈ I₁ ↔ ∀ k : K₁, φ₃ ⟨g*k.val*g⁻¹,
      plane_normal F A.E A.degree A.res A.pi A.uniformizer h hh g (hPJ hg) _ k.property⟩ =
        φ₃ k := by
  constructor
  · exact fun hi k => phase_inv_I F A.E A.degree A.res A.pi A.uniformizer h hh ψ hψ hp
      hnd A.β A.order g (Ione_le_I A hh hi) k
  · intro he
    rw [Ione_eq_inter A hh hp]
    refine ⟨?_,hg⟩
    by_contra hn
    obtain ⟨k,hk⟩ := phase_moves F A.E A.degree A.res A.pi A.uniformizer h hh ψ hψ hp hnd
      A.β A.order g (hPJ hg) hn
    exact hk (he k)

private theorem principal_separator (χ : I₁ →* ℂˣ) (he : Extends K₁ I₁ hKI φ₃ χ) :
    Separate ((I₁).subgroupOf J₁) (restrict I₁ J₁ hIP χ) := by
  intro g hg
  have hnot := mt (plane_orthogonal A hh ψ hψ hp hnd g.val g.property).mpr hg
  obtain ⟨k,hk⟩ := not_forall.mp hnot
  let l : K₁ := ⟨_,plane_normal F A.E A.degree A.res A.pi A.uniformizer h hh _
    (hPJ g.property) _ k.property⟩
  let toI (x : K₁) : (I₁).subgroupOf J₁ :=
    ⟨⟨x.val,hIP (hKI x.property)⟩,hKI x.property⟩
  refine ⟨toI k,toI l,?_,?_,?_⟩
  · apply Subtype.ext
    exact (inv_mul_cancel_right (g.val * k.val) g.val).symm
  · change χ (Subgroup.inclusion hKI l) ≠ χ (Subgroup.inclusion hKI k)
    rw [he,he]
    exact hk
  · intro x
    exact hKI (plane_normal F A.E A.degree A.res A.pi A.uniformizer h hh _
      (hPJ x.property) _ k.property)

private theorem transversal (z : ResidueField F) : T₃ z ∈ J₁ := by
  have hu : U₃ ≤ J₁ := TorusProduct.le_prod _ _ _
  exact hu (planeTransversal_mem F A.E A.degree A.res A.pi A.uniformizer h hh z)

local notation "T₁" => fun z : ResidueField F => (Subtype.mk (T₃ z) (transversal A hh z) : J₁)
local notation "T₂" => fun z : ResidueField F => (Subtype.mk (T₃ z) (hPJ (transversal A hh z)) : J₃)

include hp in
theorem plane_indices : (I₁).relIndex J₁ = residueCard F ∧ (I₃).relIndex J₃ = residueCard F := by
  letI := residueFieldFintype F
  have hc := layer_cover F A.E A.degree A.res A.pi A.uniformizer h hh
  have hs := layer_sep F A.E A.degree A.res A.pi A.uniformizer h hh hp
  refine ⟨coset_index I₁ J₁ T₁ ?_ (fun z w he => hs z w (Ione_le_I A hh he)),
    coset_index I₃ J₃ T₂ (fun g => hc _ g.property) hs⟩
  intro g
  obtain ⟨z,hz⟩ := hc _ (hPJ g.property)
  refine ⟨z,?_⟩
  rw [Ione_eq_inter A hh hp]
  exact ⟨hz,(g * (T₁ z)⁻¹).property⟩


variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (Λ : Representation ℂ (fieldLayer F A.E A.degree A.res A.pi A.uniformizer h hh) W)

set_option maxHeartbeats 1800000 in
/-- Lemma 6.1 for an arbitrary extended type over the adapted stratum.
The first induction realizes the Heisenberg representation of J¹. Its
inducing character has a line of eigenvectors, preserved by I. Frobenius
reciprocity for that line realizes Λ, and no other extension of the
quadratic formula occurs. -/
theorem even_type_line (had : A.IsAdapted ψ) (hirr : Λ.IsIrreducible)
    (hη : Representation.IsIrreducible (show Representation ℂ J₁ W from Λ.comp (Subgroup.inclusion hPJ)))
    (ha : ∀ (a : A.H) (w : W), Λ (Subgroup.inclusion
      ((hHI).trans ((hIP).trans hPJ)) a) w = (A.θ a : ℂ) • w) :
    (∃ χ : I₁ →* ℂˣ, Extends A.H I₁ hHI A.θ χ ∧ Extends K₁ I₁ hKI φ₃ χ ∧
      IsInduced ((I₁).subgroupOf J₁) (restrict I₁ J₁ hIP χ) (show Representation ℂ J₁ W from Λ.comp (Subgroup.inclusion hPJ))) ∧
    (I₃).relIndex J₃ = residueCard F ∧ Module.finrank ℂ W = residueCard F ∧
    ∃ ξ : I₃ →* ℂˣ, Extends K₁ I₃ l₃ φ₃ ξ ∧ AmbientType.Contains (W := W) I₃ J₃ i₃ Λ ξ ∧
      IsInduced ((I₃).subgroupOf J₃) (restrict I₃ J₃ i₃ ξ) Λ ∧
      ∀ τ, Extends K₁ I₃ l₃ φ₃ τ → AmbientType.Contains (W := W) I₃ J₃ i₃ Λ τ → τ = ξ := by
  letI := residueFieldFintype F
  have hm : 0 < 2*h := by omega
  have hm' : ¬ 3 ∣ 2*h := by
    intro hdiv
    exact hnd (((by decide : Nat.Prime 3).dvd_mul.mp hdiv).resolve_left (by decide))
  have hP : principal A hm = J₁ := by
    simp only [principal,show (2*h+1)/2 = h by omega]
  have bk : Heisenberg A.H J₁ ((hHI).trans hIP) A.θ :=
    transport_heisenberg hP (BK_heisenberg A hm ψ (A.minimal hm') had.1 hψ)
  have hc := layer_cover F A.E A.degree A.res A.pi A.uniformizer h hh
  have hs := layer_sep F A.E A.degree A.res A.pi A.uniformizer h hh hp
  have hc' (g : J₁) : ∃ z, (g * (T₁ z)⁻¹).val ∈ I₁ := by
    obtain ⟨z,hz⟩ := hc _ (hPJ g.property)
    refine ⟨z,?_⟩
    rw [Ione_eq_inter A hh hp]
    exact ⟨hz,(g * (T₁ z)⁻¹).property⟩
  obtain ⟨χ,hθ,hφ⟩ := principal_extension A hh ψ hψ hp hnd had
  obtain ⟨hd,hi,v,hv,he,hline⟩ :=
    principal_line A.H K₁ I₁ J₁ J₃ hHI hKI hIP hPJ A.θ φ₃ χ Λ bk hθ hφ
      (Ione_factors A hh) ha hη T₁ hc' (fun z w hzw => hs z w (Ione_le_I A hh hzw))
      (principal_separator A hh ψ hψ hp hnd χ hφ)
  have hdim : Module.finrank ℂ W = residueCard F := by
    simp only [CubicParameter.H,simpleGroup,show 2*h/2 = h by omega] at hd
    rw [principalProduct_relIndex F A.E A.degree A.res A.pi A.uniformizer h hh hp] at hd
    exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hd
  refine ⟨⟨χ,hθ,hφ,hi⟩,(plane_indices A hh hp).2,hdim,?_⟩
  exact stable_line K₁ I₃ J₃ l₃ i₃ φ₃ Λ hirr hdim T₂ (fun g => hc _ g.property) hs
    (fun g hg => plane_normal F A.E A.degree A.res A.pi A.uniformizer h hh g (i₃ hg))
    (fun g hg k => phase_inv_I F A.E A.degree A.res A.pi A.uniformizer h hh ψ hψ hp
      hnd A.β A.order g hg k)
    v hv he hline

end Even

end

end GL3LLC.ManuscriptLocalProofs
