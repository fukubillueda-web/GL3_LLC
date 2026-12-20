import GL3LLC.AutomorphicLeadingRoot
import GL3LLC.BoundaryResidueRootPlane

/-!
# The nine-element bound from leading coefficients

The leading digit records the restriction of the linearized character
to its last nontrivial unit layer. Two members of the subgroup with the
same restriction have trivial quotient by the conductor hypothesis.
Sending the identity to zero therefore embeds the subgroup in the
actual roots of the degree-nine polynomial.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicRootBound

open CubicTwistResidue StationaryQuadraticConductor BoundaryTameDescent BoundaryResidueRootPlane

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (b : ℕ) (hb : 0 < b)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))

include hb hψ hϖ

/-- Equality of scaled residues is equivalent to equality of the
characters on the last layer. This includes the zero coefficient. -/
theorem digit_eq_iff (η η' : ContinuousQuasiChar F) (c c' : F)
    (r r' : ringOfIntegers F) (hr : (r : F) = c * (ϖ : F)^b)
    (hr' : (r' : F) = c' * (ϖ : F)^b)
    (hl : ∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η u = ψ.character (c * ((u : F)-1)))
    (hl' : ∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η' u = ψ.character (c' * ((u : F)-1))) :
    residueMap F r = residueMap F r' ↔ ∀ u ∈ unitFiltration F b, η u = η' u := by
  have hpow : ord F ((ϖ : F)^b) = ((b : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer F hϖ]
    simp
  have he (u : Fˣ) (hu : u ∈ unitFiltration F b) :
      η u = η' u ↔ ψ.character ((c-c') * ((u : F)-1)) = 1 := by
    have hu' := unitFiltration_antitone F (show b/2+1 ≤ b by omega) hu
    have hh := ContinuousAddChar.map_add_eq_mul ψ.character
      ((c-c') * ((u : F)-1)) (c' * ((u : F)-1))
    rw [sub_mul, sub_add_cancel, ← sub_mul] at hh
    rw [hl u hu', hl' u hu', hh, mul_eq_right]
  rw [residueMap_eq_residueMap_iff, hr, hr', ← sub_mul]
  constructor
  · intro hr u hu
    have hmem : c-c' ∈ lattice F (1-(b : ℤ)) := by
      have hx := (div_mem_lattice_iff F _ _ (b : ℤ) (1-(b : ℤ)) hpow).mpr
        (show (c-c') * (ϖ : F)^b ∈ lattice F ((b : ℤ) + (1-b)) by
          rwa [show (b : ℤ) + (1-b) = 1 by omega])
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ hϖ.ne_zero)] at hx
    exact (he u hu).mpr ((ψ.trivialOnLattice_iff _).mpr (by omega) _
      (mul_mem_lattice F hmem (unit_displacement_mem F hb hu)))
  · intro h
    have hmem : c-c' ∈ lattice F (1-(b : ℤ)) := by
      by_contra hnot
      rw [mem_lattice, not_le] at hnot
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hnot.trans_le le_top))
      rw [← hn, WithTop.coe_lt_coe] at hnot
      obtain ⟨y, hy, hy'⟩ := ψ.isConductor.exists_ne_one_of_lt (r := n+b) (by omega)
      have hx := (div_mem_lattice_iff F _ _ _ (b : ℤ) hn.symm).mpr hy
      let u := positiveUnitOfLattice F hb ⟨_, hx⟩
      have hv := (he _ u.property).mp (h _ u.property)
      have hne : c-c' ≠ 0 := (ord_ne_top_iff F).mp (by rw [← hn]; exact WithTop.coe_ne_top)
      rw [show (u.val : F) = 1 + y / (c-c') from coe_positiveUnitOfLattice F _ _,
        add_sub_cancel_left, mul_div_cancel₀ _ hne] at hv
      exact hy' hv
    exact (mul_lattice_subset_iff F).mpr hmem _ ((mem_lattice F).mpr hpow.ge)

variable (X : Subgroup (ContinuousQuasiChar F))

/-- Equality of leading digits detects equality of subgroup members,
independently of the two choices of linearizer. -/
theorem eq_iff_digit_eq
    (hcond : ∀ η ∈ X, η ≠ 1 → IsMultiplicativeConductor F η (b+1))
    (η η' : X) (c c' : F)
    (r r' : ringOfIntegers F) (hr : (r : F) = c * (ϖ : F)^b)
    (hr' : (r' : F) = c' * (ϖ : F)^b)
    (hl : ∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u : F)-1)))
    (hl' : ∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η'.val u = ψ.character (c' * ((u : F)-1))) :
    η = η' ↔ residueMap F r = residueMap F r' := by
  rw [digit_eq_iff F b hb ψ hψ ϖ hϖ _ _ c c' r r' hr hr' hl hl']
  constructor
  · rintro rfl u _
    rfl
  intro h
  by_contra hn
  have hq : η.val / η'.val ≠ 1 := fun h => hn (Subtype.ext (div_eq_one.mp h))
  apply (hcond _ (X.div_mem η.property η'.property) hq).not_trivialOnPredecessor
  intro u hu
  change η.val u / η'.val u = 1
  exact div_eq_one.mpr (h u hu)

/-- The subgroup embeds in the root set, including zero for the identity. -/
theorem card_le_nine (S B : ResidueField F)
    (hX : ∀ η ∈ X, η ≠ 1 → IsMultiplicativeConductor F η (b+1) ∧
      ∃ c : F, ∃ hc : ord F c = ((-(b : ℤ)) : WithTop ℤ),
        (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η u = ψ.character (c * ((u : F)-1))) ∧
        let γ := residueMap F (leadingUnit F ϖ hϖ b c hc)
        γ ^ 9 + S ^ 3 * γ ^ 3 + B ^ 2 * γ = 0) :
    Finite X ∧ Nat.card X ≤ 9 := by
  classical
  let p := boundaryAdditivePolynomial S B
  have hall (η : X) : ∃ (c : F) (r : ringOfIntegers F),
      (r : F) = c * (ϖ : F)^b ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (b/2+1) → η.val u = ψ.character (c * ((u : F)-1))) ∧
      residueMap F r ∈ p.rootSet (ResidueField F) := by
    unfold p
    simp_rw [Polynomial.mem_rootSet_of_ne (boundaryAdditivePolynomial_monic S B).ne_zero,
      Polynomial.aeval_def]
    by_cases h : η.val = 1
    · refine ⟨0, 0, by simp, ?_, ?_⟩
      · intro u _
        simp [h]
      · simp [boundaryAdditivePolynomial]
    obtain ⟨_, c, hc, hl, hroot⟩ := hX _ η.property h
    refine ⟨c, leadingUnit F ϖ hϖ b c hc, rfl, hl, ?_⟩
    simpa [boundaryAdditivePolynomial_eval, boundaryAdditiveEquation] using hroot
  choose c r hr hl hroot using hall
  let f : X → p.rootSet (ResidueField F) := fun η => ⟨_, hroot η⟩
  have hinj : Function.Injective f := by
    intro η η' he
    exact (eq_iff_digit_eq F b hb ψ hψ ϖ hϖ X (fun a ha hn => (hX a ha hn).1)
      η η' _ _ _ _ (hr η) (hr η') (hl η) (hl η')).mpr (congrArg Subtype.val he)
  refine ⟨Finite.of_injective f hinj, (Nat.card_le_card_of_injective f hinj).trans ?_⟩
  rw [Nat.card_coe_set_eq]
  exact (p.ncard_rootSet_le _).trans_eq (boundaryAdditivePolynomial_natDegree S B)

end GL3LLC.AutomorphicRootBound
