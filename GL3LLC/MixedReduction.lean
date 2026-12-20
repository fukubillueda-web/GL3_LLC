import GL3LLC.MixedBoundaryComparison

/-!
# Reduction to the tame descent cases

For an actual supercuspidal of Swan prime to three the strict branch
and the even boundary with a residue root give a matching cubic induction.
In the remaining cases we produce the trace-zero presentation, its field
character and its conductor, and the precise failure of the root condition
at an even level.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicResidueData CubicComparison CubicWeil
open Section17Supercuspidal Section17ClassicalDepth CompactLineCriterion
open CubicInductionConstant CategoryTheory

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup V] [Module ℂ V] (m : ℕ) (ψ : LocalAddCharData F)
  (ρ : Representation ℂ (Group3 F) V)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

/-- A matching by actual induction from a totally ramified cubic,
including the discriminant twist. -/
def HasCubicMatch : Prop :=
  ∃ (A D : CubicParameter F m) (ξ : ContinuousQuasiChar A.E) (χ : ContinuousQuasiChar D.E),
    A.Same D ∧ A.IsAdapted ψ ∧ A.Model ψ ρ ξ ∧
    Nonempty (sigma F D.E χ ≅ LocalWeil.induced F D.E
      (χ * (discriminantDet F D.E).compNorm)) ∧
    Matches F A.E ψ m ξ ρ (sigma F D.E χ)

/-- Explicit input to the two tame descent constructions. -/
def TameCases : Prop :=
  ∃ (A : CubicParameter F m) (ξ : LocalQuasiCharData A.E) (e : ℤ) (s : F),
    A.IsAdapted ψ ∧ Occurs ρ A.H A.θ ∧ A.Model ψ ρ ξ.character ∧
    ord F (3:F) = (e:WithTop ℤ) ∧ (m:ℤ) < 6*e ∧
    A.Depressed A.N s ∧ A.tr = 0 ∧
    (∀ c : F, Algebra.norm F (A.β + algebraMap F A.E c) = A.N + s*c + c^3) ∧
    (∀ h : ℕ, m = 2*h → ¬ BoundaryRoot h A.N s A.norm_order ϖ hϖ) ∧
    ((s = 0 ∧ (∃ u, A.HasDifferent u ∧ (u:ℤ) = 3*e) ∧ ξ.conductor - 1 ≤ (m-1)/2) ∨
      ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ)):WithTop ℤ) ∧
        (∃ z : ResidueField F, z ≠ 0 ∧ s = liftSecond h ϖ z) ∧
        A.HasDifferent h ∧ ξ.conductor - 1 = h)

include hϖ in
set_option maxHeartbeats 2000000 in
/-- The strict and quartic-root branches are discharged with no
hypothesis supplying a stratum, field, or adapted model. -/
theorem mixed_reduction (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
    (hρ : IsSupercuspidal ρ) (hsw : swanConductor F ρ = m) (hp : ¬ 3 ∣ m) :
    HasCubicMatch m ψ ρ ∨ TameCases m ψ ρ ϖ hϖ := by
  classical
  obtain ⟨⟨A,_,had,ho,_⟩,_⟩ := minimal_cubic_types F ρ ψ hψ m hρ p₃ hsw hp
  obtain ⟨w,_,hw⟩ :=
    CubicWildDifferent.exists_w F A.E A.degree A.res p₃ A.pi A.uniformizer
  rcases lt_or_ge (2*w) m with hlt | hb
  · obtain ⟨D,k,ξ,_,_,_,hadD,_,_,_,hmodel,_,hmatch⟩ :=
      A.mixed_strict ψ hψ hψ₀ hp w hw hlt had.1 ρ hρ ho
    exact .inl ⟨D,D,ξ,ξ*k,D.same_refl,hadD,hmodel,
      LocalWeil.twist_induced F D.E (ξ*k) (discriminantDet F D.E), hmatch⟩
  obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff F).mpr (by norm_num : (3:F) ≠ 0))
  obtain ⟨_,hsmall,B,g,s,ξ,_,hadB,hoB,hmodel,hB,htr,hnorm,_,hs⟩ :=
    A.mixed_depressed ψ hψ p₃ hp w hw hb e he.symm ϖ hϖ had ρ hρ ho
  have hN := B.depressed_norm_eq hp A.N s hB
  rw [← hN] at hB hnorm
  by_cases hroot : ∃ h, m = 2*h ∧ BoundaryRoot h B.N s B.norm_order ϖ hϖ
  · obtain ⟨h,hm,hr⟩ := hroot
    have hs' : s = 0 ∨ ord F s = ((-(h:ℤ)):WithTop ℤ) := by
      rcases hs with hzero | ⟨hm',ho',_⟩
      · exact .inl hzero.1
      · exact .inr (by rwa [show h = w by omega])
    obtain ⟨D,_,χ,hBD,_,_,_,_,_,_,hi,hmatch⟩ :=
      B.mixed_boundary ψ hψ hψ₀ h hm hp e he.symm (by omega) B.N s hB hs' B.norm_order
        ϖ hϖ hadB ρ ξ.character hmodel hr
    exact .inl ⟨B,D,ξ.character,χ,hBD,hadB,hmodel,hi,hmatch⟩
  refine .inr ⟨B,ξ,e,s,hadB,hoB,hmodel,he.symm,hsmall,hB,htr,hnorm,
    fun h hm hr => hroot ⟨h,hm,hr⟩,?_⟩
  rcases hs with ⟨hz,_,hu,hc⟩ | hs
  · exact .inl ⟨hz,hu,hc⟩
  · exact .inr ⟨w,hs⟩

end GL3LLC.CubicParameter
