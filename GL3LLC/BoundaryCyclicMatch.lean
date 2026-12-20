import GL3LLC.BoundaryCubicGalois
import GL3LLC.BoundaryCyclicCharacter
import GL3LLC.MixedBoundaryComparison
import GL3LLC.CyclicWeilSign

/-!
# Matching by cyclic cubic induction at a split boundary root

The leading square class supplies a cyclic field for the normalized
character. Splitting of the quartic gives nine self-twists of the same
induction whose local factors match those on the automorphic side.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData CubicTwistResidue
open CubicWeil CubicComparison Section17Supercuspidal BoundaryConstruction

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  [AddCommGroup V] [Module ℂ V] (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h b : ℕ) (hh : h = 2*b) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s : F) (heq : A.Depressed N s)
  (hs : s = 0 ∨ ord F s = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s * (ϖ:F)^h)
  (y : ResidueField F)
  (hy : y^4 - residueMap F v₀ * y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0)
  (hy0 : y ≠ 0) (hsq : IsSquare (-y))
  (hsplit : (boundaryQuartic (residueMap F v₀)
    (residueMap F (leadingUnit F ϖ hϖ m N hN))).Splits)
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

include hψ hψ₀ hh hm hp he hlt heq hs hv₀ hy hy0 hsq hsplit had hmodel in
/-- A single cyclic induction realizes all the twisted comparisons, has
nine self-twists, and has lower break `b` for every nonidentity conjugation. -/
theorem cyclic_match :
    ∃ (D : CubicParameter F m) (χ : ContinuousQuasiChar D.E) (_ : IsGalois F D.E),
      D.HasDifferent h ∧ IsMultiplicativeConductor D.E χ (h+1) ∧
      Matches F A.E ψ m ξ ρ (LocalWeil.induced F D.E χ) ∧
      Nat.card (SelfTwist.X (LocalWeil.induced F D.E χ)) = 9 ∧
      ∀ g : D.E ≃ₐ[F] D.E, g ≠ 1 →
        ord D.E (g (D.pi : D.E) / (D.pi : D.E) - 1) = ((b:ℤ):WithTop ℤ) := by
  obtain ⟨D,t,a,k,χ,hd,hAD,_,hc,hsec,_,ht,ha,hn,hr,hk,hcorr,hχ,_,hind⟩ :=
    A.boundary_normalized_character ψ hψ hψ₀ h hm hp e he hlt N s heq hs hN
      ϖ hϖ v₀ hv₀ y hy had ξ hmodel.1
  have hev : Even h := ⟨b, by omega⟩
  letI hgal := D.boundary_galois h hev hm hp e he hlt ht ϖ hϖ y hy0 hsq hsec
  refine ⟨D,χ,hgal,hd,hind.1,?_,?_,?_⟩
  · have hf := A.boundary_weil_formulas D ψ hψ hψ₀ h hm hp had.1 t hAD hc
      (A.depressed_trace hp N s heq) hd a ha hn ξ hmodel.1 k χ hk hcorr hχ hind
    obtain ⟨_,I,η,hη,hi⟩ := hmodel
    have hm' : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
    have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm' hp ψ hψ
      (ringChar.eq _ 3) A.β A.order ξ I η hη ρ hi
    have hodd : Odd (Module.finrank F D.E) := by rw [D.degree]; exact ⟨1,rfl⟩
    rw [← sigma_eq_induced_of_odd F D.E hodd χ]
    exact of_weil_formulas F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm' A.β A.order
      ξ I η hη ρ hi hρ (ringChar.eq _ 3) hp _ hf
  · letI := Fintype.ofFinite (D.E ≃ₐ[F] D.E)
    haveI : Nontrivial (D.E ≃ₐ[F] D.E) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, D.degree]
      decide)
    obtain ⟨g, hg⟩ := exists_ne (1 : D.E ≃ₐ[F] D.E)
    exact (A.boundary_cyclic_splitting D ψ hψ₀ h hm hp hd a hn ξ χ hind g hg _ _ y
      (norm_digit_ne_zero ϖ hϖ N hN) hy hr).2 hsplit
  · intro g hg
    obtain ⟨c, _, hc', ho⟩ := D.cyclic_break h hd g hg
    rwa [show b = c by omega]

end GL3LLC.CubicParameter
