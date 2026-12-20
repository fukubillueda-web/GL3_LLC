import GL3LLC.AutomorphicLargeClass
import GL3LLC.DeligneHenniartWeil

/-!
# Deligne–Henniart at the half-break threshold

Deligne–Henniart, Sur la variation, par torsion, des constantes
locales d'équations fonctionnelles de fonctions L, Inventiones 64
(1981), §§0.5–0.7 pp. 92–93, Theorem 4.6 and Lemma 4.7 p. 110,
https://publications.ias.edu/sites/default/files/Number43.pdf.

The wild representation is a line of positive Swan exponent d.
Use the virtual representation V minus dim V copies of the trivial
line, with V smooth irreducible of upper break Sw(V)/dim V. The
strict half-break bound is written without fractions. Shifting the
line by the unramified absolute value to the power s−1/2 preserves
the wild break and the coefficient on positive units.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open LocalWeil CubicInductionConstant MonomialInduction IwahoriDeterminantPhase

namespace DeligneHenniart

/-- The rank-one twisting case with a possibly wild irreducible
multiplier. The coefficient here satisfies the truncated exponential
condition in Lemma 4.7. -/
axiom irreducible_line (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F) (V : FDRep ℂ (W F))
    (hs : smooth F V) (hi : Irreducible F V)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hpos : 0 < d)
    (hgap : 2 * swan F V < d * Module.finrank ℂ V)
    (g : W F) (hE : ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + x^2/2 → ν.character u = ψ.character ((recMap F g:F) * x))
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (twist V (lift F ν.character)) ψ s =
      (determinantCharacter V g : ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ Module.finrank ℂ V

end DeligneHenniart

namespace RankThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hchar : residueCharacteristic F = 3)
    (ψ : LocalAddCharData F)

include hchar in
theorem WeilClass.large_twist_eps (r : WeilClass F)
    (ν : LocalQuasiCharData F) (hgap : 2*r.swan < 3*(ν.conductor-1))
    (c : Fˣ) (hc : TwistCoefficient F ψ ν (c:F)) (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    (r.twist ν.character).eps ψ s =
      (r.det c : ℂ)⁻¹ * lineEpsilon F ν ψ Γ s ^ 3 := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  let d := ν.conductor-1
  have hd : ν.conductor = d+1 := by unfold d; omega
  obtain ⟨g,hg⟩ := (reciprocity F).1 c
  have he : ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + x^2/2 → ν.character u = ψ.character ((recMap F g:F) * x) := by
    rw [hg]
    exact DeligneHenniart.truncated F ψ ν d hd hchar c hc.2
  rw [Weil.swan_cls _ ψ] at hgap
  have hh := DeligneHenniart.irreducible_line F hchar ψ R.rep R.sm R.irr ν d hd
    (by unfold d; omega) (by rw [R.dim]; unfold d; omega) g he Γ s
  rw [R.det_spec,lift_apply,hg,R.dim] at hh
  rw [← Weil.cls_twist,Weil.eps_cls,Weil.det_cls]
  exact hh

include hchar in
theorem large_twist_match (hψ : ψ.conductor = -1)
    (a : AutoClass F) (r : WeilClass F) (hp : ¬ 3 ∣ a.swan)
    (hdet : a.Scalar r.det) (hsw : r.swan = a.swan)
    (ν : LocalQuasiCharData F) (hgap : 2*a.swan < 3*(ν.conductor-1)) (s : ℂ) :
    (r.twist ν.character).eps ψ s = (a.twist ν.character).eps ψ s := by
  obtain ⟨x,hx⟩ := exists_twistCoefficient F hchar ψ hψ ν
  have ho : x ≠ 0 := by
    rcases hx.1 with h|h
    · omega
    · exact (ord_ne_top_iff F).mp (by rw [h.2]; simp)
  let c := Units.mk0 x ho
  obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := ν) (ψ := ψ)
  exact (WeilClass.large_twist_eps hchar ψ r ν (by rwa [hsw]) c hx Γ s).trans
    (a.large_twist_eps r.det hdet hp hchar ψ hψ ν hgap c hx Γ s).symm

end RankThree
end GL3LLC
