import GL3LLC.BoundaryNormDescent
import GL3LLC.BoundaryPrimitive

/-!
# The mixed-characteristic construction

The octic descent covers every character twist. The proof uses
the same extension for all twists and keeps primitivity for the
rootless nonzero boundary case.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.CubicParameter

open LocalWeil CubicComparison GodementJacquet Section17Supercuspidal
open BoundaryTameBase BoundaryTraceNormalization BoundaryCompositum
open ArtinTraceCharacter Section17ClassicalDepth CompactInducedLine
open CubicResidueData AutomorphicCubic CubicInductionConstant
open BoundaryOcticPlane BoundaryTameSplittingCompletion2 BoundaryCharacterAction
open CubicStationaryArithmetic

variable {F M : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup M] [Module ℂ M] {m : ℕ}
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (ρ : Representation ℂ (Group3 F) M)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (A : CubicParameter F m) (ξ : LocalQuasiCharData A.E)

private theorem splitting_uniformizer (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] :
    ∃ pi : ringOfIntegers T, (ValuativeRel.valuation T).IsUniformizer (pi:T) := by
  obtain ⟨x,hx⟩ := exists_ord_eq T 1
  exact ⟨⟨x,(mem_lattice_zero_iff T).mp (by rw [mem_lattice,hx]; simp)⟩,
    (ord_eq_one_iff_isUniformizer T x).mp hx⟩

include hψ hψ₀ hp in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- The octic extension supplies a single Weil representation independent
of the twist. A nonzero second coefficient with no quartic root forces
primitivity. -/
theorem tame_descent (had : A.IsAdapted ψ) (hmodel : A.Model ψ ρ ξ.character)
    (hc : ξ.conductor - 1 ≤ m/2)
    (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (m:ℤ) < 6*e)
    (N s : F) (hA : A.Depressed N s) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
    (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) ∧
      ¬ BoundaryRoot (m := m) h N s hN ϖ hϖ) :
    ∃ R : FDRep ℂ (W F), Matches F A.E ψ m ξ.character ρ R ∧
      irreducibleOnInertia F R ∧ (s ≠ 0 → ¬ SelfTwist.PermutedLines R) := by
  obtain ⟨T,fT,vT,tT,lT,aT,uT,finT,splT,hg,_,ht,_,_,⟨b,hb⟩,hfour⟩ :=
    BoundaryOctic.boundary_tame_splitting F m N s hN ϖ hϖ hs
  letI := Algebra.charZero_of_charZero F T
  letI := BoundaryOctic.residue_three F T
  obtain ⟨K,fK,vK,tK,lK,aK,jK,kK,uK,jv,kv,finK,finE,finT',tf,tg,hdeg,hres,hK,hidx⟩ :=
    exists_compositum F A.E T A.degree A.res ht
  have hs' : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) := by
    rcases hs with hz | ⟨h,hm,ho,_⟩
    · exact Or.inl hz
    · exact Or.inr ⟨h,hm,ho⟩
  obtain ⟨ϖT,hϖT⟩ := splitting_uniformizer T
  obtain ⟨pi,hpi,θ,I,κ,φ,D,χ,hgal,R,hC,hCM,hφ,_,hsc,hD,hχ,hM,hn,hx,hdigits,
    hst,hsm,hd,hw,hI,hi,hdet,hiT,hsw⟩ :=
    A.boundary_extension T K ht hK hidx ψ hψ hp had ξ hmodel.1 hc hdeg hres
      hψ₀ N s hA hN hs' b hb ϖT hϖT e he hlt
  letI : Algebra.IsSeparable T D.E := hgal.1
  have hm : 0 < m := by omega
  have hb₀ : 0 < b := by
    have := Nat.mul_pos (ramificationIndex_pos F T) hm
    omega
  have hdet' : ∀ g, determinantCharacter R g = ξ.character (A.scalarUnits (recMap F g)) :=
    fun g => DFunLike.congr_fun hdet g
  refine ⟨R,?_,hI,?_⟩
  · have hart := hsw
    rw [swan_of_irreducible F R hi (by omega), hd] at hart
    obtain ⟨J,η,hη,hind⟩ := hmodel.2
    have p₃ := ringChar.eq (ResidueField F) 3
    have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm hp
      ψ hψ p₃ A.β A.order ξ.character J η hη ρ hind
    have hπ := model_swan F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm A.β A.order
      ξ.character J η hη ρ hind hρ p₃ hp
    let C : CubicParameter T (4*b) := .mk K hdeg hres pi hpi (algebraMap A.E K A.β)
      (hb ▸ A.pullback_order T K hidx) θ
    have hu := ord_index_top F T ht
    let u := Units.mk0 (ramificationIndex F T:T) ((ord_ne_top_iff T).mp (by rw [hu]; simp))
    have hψT := TameHighCoefficient.trace_conductor F T p₃ ht ψ hψ
    have hp' : ¬ 3 ∣ 4*b := hb ▸ pullback_prime T ht hp
    have hM' := C.scale_match D (traceAddCharData F T ψ) hψT hp' (rep I κ)
      (ContinuousQuasiChar.compNorm (S := K) ξ.character) hCM u hu φ hφ hsc χ hM
    obtain ⟨i⟩ := hiT
    refine ⟨hd,hsm,hi,hw,by omega,hsw,hρ,hπ,hdet',?_,
      A.norm_descent ρ ξ.character ψ hψ hp hmodel R hsm hi hw hd hdet' T ht
        (4*b) hb C hK hidx rfl (rep I κ) hCM _ i hM'⟩
    intro t v
    have hu : Units.map (algebraMap F (Mat F)).toMonoidHom t = A.unitEmb (A.scalarUnits t) :=
      Units.ext (A.embed.commutes (t:F)).symm
    rw [hu]
    exact central_character F A.E A.degree A.res A.pi A.uniformizer ψ m A.β ξ.character
      J η hη ρ hind t v
  · intro hne
    obtain ⟨h,hm',ho,_⟩ := hs.resolve_left hne
    exact BoundaryPrimitive.primitive F T m N s hN hs' b hb hb₀ ϖT hϖT φ hφ
      (induced T D.E χ) hM.2.1 hM.1 hn hdigits (normalized_trace_invariant F T ψ φ hsc)
      hst (hfour h hm' ho).1 R hiT

include hψ hψ₀ hp hϖ in
set_option maxHeartbeats 900000 in
/-- Every mixed-characteristic supercuspidal of Swan prime to three has
a wild-irreducible parameter matching all twists of every conductor.
The cubic presentation and field character are retained. -/
theorem mixed_matching (hρ : IsSupercuspidal ρ) (hsw : swanConductor F ρ = m) :
    ∃ (C : CubicParameter F m) (μ : LocalQuasiCharData C.E) (R : FDRep ℂ (W F)),
      C.IsAdapted ψ ∧ C.Model ψ ρ μ.character ∧ Matches F C.E ψ m μ.character ρ R := by
  rcases mixed_reduction m ψ ρ ϖ hϖ hψ hψ₀ hρ hsw hp with
    ⟨C,D,η,χ,_,had,hmodel,_,hM⟩ |
    ⟨C,μ,e,s,had,_,hmodel,he,hlt,hA,_,_,hnr,hcond⟩
  · let μ := canonicalLocalQuasiCharData C.E η
    exact ⟨C,μ,_,had,hmodel,hM⟩
  · have hc : μ.conductor-1 ≤ m/2 := by
      rcases hcond with ⟨_,_,h⟩ | ⟨h,hm,_,_,_,hcon⟩ <;> omega
    have hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) ∧
        ¬ BoundaryRoot (m := m) h C.N s C.norm_order ϖ hϖ := by
      rcases hcond with ⟨hz,_⟩ | ⟨h,hm,ho,_⟩
      · exact Or.inl hz
      · exact Or.inr ⟨h,hm,ho,hnr h hm⟩
    obtain ⟨R,hR,_⟩ := tame_descent ψ hψ hψ₀ hp ρ ϖ hϖ C μ had hmodel hc e he hlt
      C.N s hA C.norm_order hs
    exact ⟨C,μ,R,had,hmodel,hR⟩

include hψ hψ₀ hp in
/-- Theorem mixed-all-minimal in the introduction's normalization.
The central character is exhibited on scalars and every standard
epsilon identity is quantified over continuous quasi-characters. -/
theorem mixed_all_minimal (hρ : IsSupercuspidal ρ) (hsw : swanConductor F ρ = m) :
    ∃ (R : FDRep ℂ (W F)) (ω : ContinuousQuasiChar F),
      Module.finrank ℂ R = 3 ∧ smooth F R ∧ LocalWeil.Irreducible F R ∧
      irreducibleOnWildInertia F R ∧ LocalWeil.swan F R = m ∧
      (∀ g : W F, determinantCharacter R g = ω (recMap F g)) ∧
      (∀ (t : Fˣ) (v : M), ρ (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
        (ω t : ℂ) • v) ∧
      ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
        LocalWeil.epsilon F (MonomialInduction.twist R (lift F ν)) ψ s =
          GodementJacquet.epsilon F (GodementJacquet.twist F ρ ν) ψ s := by
  obtain ⟨π,hπ⟩ := splitting_uniformizer F
  obtain ⟨C,μ,R,_,_,hM⟩ := mixed_matching ψ hψ hψ₀ hp ρ π hπ hρ hsw
  let ω : ContinuousQuasiChar F := ⟨μ.character.toMonoidHom.comp C.scalarUnits,
    μ.character.continuous.comp (Units.continuous_map (LanglandsFirstMainLemma.continuous_algebraMap F C.E))⟩
  have he := epsilon_all F ψ m μ.character ρ R hM
  obtain ⟨hd,hs,hi,hw,_,hr,_,_,hdet,hω,_⟩ := hM
  exact ⟨R,ω,hd,hs,hi,hw,hr,hdet,hω,he⟩

end GL3LLC.CubicParameter
