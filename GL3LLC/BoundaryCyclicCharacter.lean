import GL3LLC.BoundaryCyclicDigit
import GL3LLC.CyclicWeilQuotient
import GL3LLC.BoundaryArtinSchreier

/-!
# Cyclic inducing characters and splitting of the boundary quartic

For the normalized pair returned by boundary_normalized_character, the
second conjugation quotient on the compatible uniformizer is Ψ(hr₁).
It is trivial exactly in the split case, where the induced representation
has nine self-twists.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CyclicCubicQuotient CubicResidueData ResidualCharThree BoundaryConstruction

section Character

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A D : CubicParameter F m) [IsGalois F D.E]
  (ψ : LocalAddCharData F) (hψ₀ : NormalizedPsi F ψ) (h : ℕ)
  (hm : m = 2*h) (hp : ¬ 3 ∣ m) (hd : D.HasDifferent h)
  (a : ResidueField F) (hn : D.Normalized a)
  (r₁ : ResidueField F) (hr : r₁ = a * D.derivativeDigit h hd ^ 2)
  (ξ : ContinuousQuasiChar A.E) (χ : ContinuousQuasiChar D.E)
  (hind : A.BoundaryInduction D ψ h ξ χ)
  (g : D.E ≃ₐ[F] D.E) (hg : g ≠ 1)

local notation "Ψ" => absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0
local notation "π" => (D.pi : D.E)
local notation "πu" => Units.mk0 (D.pi : D.E) D.uniformizer.ne_zero
local notation "ν₂" => quotient g (quotient g χ)

omit [CharZero F] in
include hg hd in
theorem cyclic_break :
    ∃ b : ℕ, 0 < b ∧ h = 2*b ∧ ord D.E (g π / π - 1) = ((b:ℤ):WithTop ℤ) := by
  obtain ⟨b,hb,ho,hd'⟩ := CyclicCubicDerivative.exists_break F D.E D.degree
    D.res D.pi D.uniformizer g hg
  have he : (h:ℤ) + 2 = 2*(b:ℤ)+2 := WithTop.coe_eq_coe.mp (hd.symm.trans hd')
  exact ⟨b,hb,by omega,ho⟩

include hg hm hd hr hind hn hψ₀ in
/-- The cyclic quotient formula of prop:boundary-quartic-frobenius. -/
theorem cyclic_second_phase : ν₂ πu = Ψ ((h:ResidueField F) * r₁) := by
  obtain ⟨b,hb,hh,hbreak⟩ := D.cyclic_break h hd g hg
  obtain ⟨z,_,hz⟩ := CyclicCubicVariation.exists_digit F D.E D.degree D.res
    D.pi D.uniformizer g b hb hbreak
  have hD := D.cyclic_derivative_digit g hg h hd b hh hb hbreak z hz
  obtain ⟨x,hx,hval⟩ := D.boundary_inducing_digit ψ hψ₀ h (by omega) hm hd a hn χ
    hind.2.1 ((b:ResidueField F) * z^2)
  have hχ := hind.1
  rw [hh] at hx hχ
  rw [second_uniformizer F D.E D.degree D.res D.pi D.uniformizer g b hb hbreak
    χ hχ z hz x hx, hval, hr, hD]
  congr 1
  rw [hh]
  push_cast
  have hthree : (3:ResidueField F) = 0 := CharP.cast_eq_zero _ 3
  linear_combination -a*(b:ResidueField F)*z^4 * hthree

include hg hm hd hind hn hψ₀ hp in
theorem boundary_cyclic_splitting (C B y : ResidueField F) (hB : B ≠ 0)
    (hy : y^4 - C*y^3 + B^2 = 0) (hrel : y^2/B = a * D.derivativeDigit h hd ^ 2) :
    (ν₂ = 1 ↔ (boundaryQuartic C B).Splits) ∧
      ((boundaryQuartic C B).Splits →
        Nat.card (SelfTwist.X (LocalWeil.induced F D.E χ)) = 9) := by
  obtain ⟨b,hb,hh,hbreak⟩ := D.cyclic_break h hd g hg
  have hχ := hind.1
  rw [hh] at hχ
  have hp' : ¬ 3 ∣ 2*h := fun hdiv => hp (hm.symm ▸ hdiv)
  have hp'' : ¬ 3 ∣ b := by omega
  letI := residueFieldFintype F
  have he : ν₂ = 1 ↔ (boundaryQuartic C B).Splits := by
    rw [second_eq_one_iff F D.E D.degree D.res D.pi D.uniformizer g b hb hbreak χ hχ,
      A.cyclic_second_phase D ψ hψ₀ h hm hd a hn _ hrel ξ χ hind g hg,
      BoundaryArtinSchreier.splits_iff_phase_mul hB hy h hp']
  exact ⟨he, fun hs => LocalWeil.cyclic_nine F D.E D.degree D.res D.pi D.uniformizer
    g hg b hb hp'' hbreak χ hχ (he.mpr hs)⟩

end Character

open CubicStationaryArithmetic
open CubicResidueData CubicTwistResidue AutomorphicCubic ResidualCharThree
open ArtinTraceCharacter GodementJacquet Section17IwahoriPowers

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s₀ : F) (hA : A.Depressed N s₀)
  (hs₀ : s₀ = 0 ∨ ord F s₀ = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)
  (y : ResidueField F)
  (hy : y^4 - residueMap F v₀ * y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0)
  (had : A.IsAdapted ψ) (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)

local notation "B₀" => (residueMap F (leadingUnit F ϖ hϖ m N hN))
local notation "P₀" => (boundaryQuartic (residueMap F v₀) B₀)

include hψ hψ₀ hm hp he hlt hA hs₀ hv₀ hy had hξ in
/-- From the given quartic root, obtain the actual normalized inducing
data and the cyclic part of prop:boundary-quartic-frobenius. -/
theorem boundary_quartic_frobenius :
    ∃ (D : CubicParameter F m) (a : ResidueField F) (k χ : ContinuousQuasiChar D.E)
        (hd : D.HasDifferent h),
      A.Same D ∧ D.IsSimple ψ ∧ a ≠ 0 ∧ D.Normalized a ∧
      y^2/B₀ = a * D.derivativeDigit h hd ^ 2 ∧
      D.IsCorrection ψ hψ h a k ∧ D.Corrected ψ k (jmin m h) ∧
      A.BoundaryValues D k ξ (ξ A.paramUnit * ψ.character D.tr) χ ∧
      A.BoundaryInduction D ψ h ξ χ ∧
      ∀ [IsGalois F D.E] (g : D.E ≃ₐ[F] D.E), g ≠ 1 →
        quotient g (quotient g χ) (Units.mk0 (D.pi:D.E) D.uniformizer.ne_zero) =
          absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0 (h*(y^2/B₀)) ∧
        (quotient g (quotient g χ) = 1 ↔ (P₀).Splits) ∧
        ((P₀).Splits → Nat.card (SelfTwist.X (LocalWeil.induced F D.E χ)) = 9) := by
  obtain ⟨D,t,a,k,χ,hd,ht,hs,_,_,_,_,ha,hn,hr,hk,hc,hv,_,hind⟩ :=
    A.boundary_normalized_character ψ hψ hψ₀ h hm hp e he hlt N s₀ hA hs₀ hN
      ϖ hϖ v₀ hv₀ y hy had ξ hξ
  refine ⟨D,a,k,χ,hd,⟨t,ht⟩,hs,ha,hn,hr,hk,hc,hv,hind,?_⟩
  intro _ g hg
  exact ⟨A.cyclic_second_phase D ψ hψ₀ h hm hd a hn _ hr ξ χ hind g hg,
    A.boundary_cyclic_splitting D ψ hψ₀ h hm hp hd a hn ξ χ hind g hg _ _ y
      (norm_digit_ne_zero ϖ hϖ N hN) hy hr⟩

end GL3LLC.CubicParameter
