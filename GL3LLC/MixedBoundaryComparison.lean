import GL3LLC.BoundaryComparison
import GL3LLC.MixedStrictComparison
import GL3LLC.MinimalCubicTypes

/-!
# Cubic induction in the mixed-characteristic boundary range

A residue root at the even boundary gives a single inducing character
with the correct central action and a matching for every determinant
twist, at every complex value of the local variable.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData CubicTwistResidue
open CubicWeil CubicComparison Section17Supercuspidal CubicInductionConstant
open CategoryTheory CubicStationaryArithmetic

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  [AddCommGroup V] [Module ℂ V] (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s : F) (heq : A.Depressed N s)
  (hs : s = 0 ∨ ord F s = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

/-- The residue quartic, with the first coefficient allowed to vanish.
The existential integer v represents the unique integral element sϖ^h. -/
def BoundaryRoot : Prop :=
  ∃ (v : ringOfIntegers F) (y : ResidueField F), (v:F) = s * (ϖ:F)^h ∧
    y^4 - residueMap F v * y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0

omit [CharZero F] [CharP (ResidueField F) 3] in
include hs hϖ in
theorem boundary_coefficient : ∃ v : ringOfIntegers F, (v:F) = s * (ϖ:F)^h := by
  rcases hs with rfl | ho
  · exact ⟨0, by simp⟩
  · exact ⟨leadingUnit F ϖ hϖ h s ho, rfl⟩

include hψ hψ₀ hm hp he hlt heq hs had hmodel in
set_option maxHeartbeats 2200000 in
/-- Theorem mixed-boundary. The isomorphism to a line induction also
exhibits imprimitivity of the discriminant-twisted Weil representation. -/
theorem mixed_boundary (hroot : BoundaryRoot h N s hN ϖ hϖ) :
    ∃ (D : CubicParameter F m) (k χ : ContinuousQuasiChar D.E),
      A.Same D ∧ D.IsSimple ψ ∧ D.HasDifferent h ∧
      Algebra.adjoin F ({D.β} : Set D.E) = ⊤ ∧
      D.Corrected ψ k (jmin m h) ∧
      A.BoundaryValues D k ξ (ξ A.paramUnit * ψ.character D.tr) χ ∧
      IsMultiplicativeConductor D.E χ (h+1) ∧
      Nonempty (sigma F D.E χ ≅ LocalWeil.induced F D.E
        (χ * (discriminantDet F D.E).compNorm)) ∧
      Matches F A.E ψ m ξ ρ (sigma F D.E χ) := by
  obtain ⟨v,y,hv,hy⟩ := hroot
  obtain ⟨D,g,a,k,χ,hd,hAD,hsD,hc,_,_,_,ha,hn,_,hk,ht,hχ,_,hw⟩ :=
    A.boundary_normalized_character ψ hψ hψ₀ h hm hp e he hlt N s heq hs hN ϖ hϖ
      v hv y hy had ξ hmodel.1
  have hf := A.boundary_weil_formulas D ψ hψ hψ₀ h hm hp had.1 g hAD hc
    (A.depressed_trace hp N s heq) hd a ha hn ξ hmodel.1 k χ hk ht hχ hw
  obtain ⟨_,I,η,hη,hi⟩ := hmodel
  have hm' : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
  have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm' hp ψ hψ
    p₃ A.β A.order ξ I η hη ρ hi
  exact ⟨D,k,χ,⟨g,hAD⟩,hsD,hd,(D.minimal hp).1,ht,hχ,hw.1,
    LocalWeil.twist_induced F D.E χ (discriminantDet F D.E),
    of_weil_formulas F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm' A.β A.order
      ξ I η hη ρ hi hρ p₃ hp _ hf⟩

end GL3LLC.CubicParameter
