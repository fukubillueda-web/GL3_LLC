import GL3LLC.BoundaryOcticDigits
import GL3LLC.BoundaryResidueAction

/-!
# Ramification and residue degrees of the boundary octic splitting field

When the half-level is even, a scaled root reduces to a nonzero element
moved by the square of a Galois automorphism. When it is odd, the root
order instead forces ramification.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticInertia

open BoundaryOcticOrder BoundaryOcticDigits BoundaryTameSplittingCompletion2 BoundaryResidueAction

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [CharP (ResidueField F) 3]
  (m h : ℕ) (hm : m = 2*h) (N s : F)
  (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (x : T) (hx : x ∈ (integralBoundaryOctic s N).rootSet T)
  (hdeg : Module.finrank F T = 4)
  (hneg : ∃ g : Gal(T/F), g (g x) = -x)
  (hmove : ∃ a : ResidueField T, ∃ g : Gal(T/F), BoundaryResidueAction.action F T g a ≠ a)

omit [CharP (ResidueField F) 3] in
private theorem action_pow (g : Gal(T/F)) :
    (action F T g) ^ (residueDegree F T) = 1 := by
  -- Compare the two residue module structures through field cardinalities.
  have hcard : Nat.card (ResidueField T) = Nat.card (ResidueField F) ^ residueDegree F T := by
    rw [residueDegree_eq_finrank_residueField]
    exact Module.natCard_eq_pow_finrank
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  letI : Module (ResidueField F) (ResidueField T) := Algebra.toModule
  have hd : residueDegree F T = Nat.card Gal((ResidueField T)/(ResidueField F)) := by
    apply Nat.pow_right_injective (show 2 ≤ Nat.card (ResidueField F) from Finite.one_lt_card)
    dsimp only
    rw [← hcard, IsGalois.card_aut_eq_finrank]
    exact Module.natCard_eq_pow_finrank
  rw [hd]
  exact pow_card_eq_one'

include hm hN hs hϖ hx hneg in
private theorem even_moved (he : Even h) :
    ∃ a : ResidueField T, ∃ g : Gal(T/F), (action F T g ^ 2) a ≠ a := by
  obtain ⟨i, hi⟩ := he
  obtain ⟨g, hg⟩ := hneg
  let z := x * algebraMap F T (ϖ : F)^i
  have hz : ord T z = 0 := by
    have hsq : z^2 = x^2 * algebraMap F T (ϖ:F)^h := by
      rw [hi, pow_add]
      dsimp [z]
      ring
    have h := square_order F T m h hm N s hN hs ϖ hϖ x hx
    rw [← hsq, ord_pow] at h
    exact le_antisymm ((nsmul_nonpos_iff (by decide : (2:ℕ) ≠ 0)).mp h.le)
      ((nsmul_nonneg_iff (by decide : (2:ℕ) ≠ 0)).mp h.ge)
  let u : ringOfIntegers T := ⟨z, (ord_nonneg_iff_mem_integer T _).mp hz.ge⟩
  have hu : residueMap T u ≠ 0 := by
    rw [Ne, residueMap_eq_zero_iff, mem_lattice]
    change ¬ ((1:ℤ) : WithTop ℤ) ≤ ord T z
    rw [hz]
    norm_num
  have hgu : galoisIntegerEquiv F T (g^2) u = -u := by
    apply Subtype.ext
    change (g^2) z = -z
    rw [pow_two, AlgEquiv.mul_apply]
    unfold z
    rw [map_mul, map_pow, g.commutes, map_mul, map_pow, g.commutes, hg, neg_mul]
  letI : CharP (ResidueField T) 3 :=
    CharP.of_ringHom_of_ne_zero (extensionResidueMap F T) 3 (by decide)
  have h2 : (2 : ResidueField T) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime (ResidueField T) Nat.prime_two (by decide : 3 ≠ 2)
  refine ⟨residueMap T u, g, ?_⟩
  rw [← map_pow, action_residue, hgu, map_neg]
  intro heq
  apply mul_ne_zero h2 hu
  linear_combination -heq

include hm hN hs hϖ hx hdeg hneg hmove in
/-- The parity of the half-level determines the ramification index
and residue degree of the degree-four extension. -/
theorem parity :
    (Even h → ramificationIndex F T = 1 ∧ residueDegree F T = 4) ∧
      (Odd h → ramificationIndex F T = 2 ∧ residueDegree F T = 2) := by
  have hef := finrank_eq_ramificationIndex_mul_residueDegree F T
  rw [hdeg] at hef
  have hd : residueDegree F T ∣ 2 ^ 2 :=
    ⟨ramificationIndex F T, by rw [mul_comm]; exact hef⟩
  obtain ⟨n, hn, hfn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hcases : residueDegree F T = 2 ∨ residueDegree F T = 4 := by
    obtain ⟨a, g, ha⟩ := hmove
    have hp := action_pow F T g
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · rw [hfn, pow_zero, pow_one] at hp
      exact False.elim (ha (DFunLike.congr_fun hp a))
    · exact Or.inl hfn
    · exact Or.inr hfn
  constructor
  · intro he
    rcases hcases with hf | hf
    · obtain ⟨a, g, ha⟩ := even_moved F T m h hm N s hN hs ϖ hϖ x hx hneg he
      have hp := action_pow F T g
      rw [hf] at hp
      exact False.elim (ha (DFunLike.congr_fun hp a))
    · rw [hf] at hef
      exact ⟨by omega, hf⟩
  · rintro ⟨k, hk⟩
    rcases hcases with hf | hf
    · rw [hf] at hef
      exact ⟨by omega, hf⟩
    · rw [hf] at hef
      have he : ramificationIndex F T = 1 := by omega
      have hdiv := (root_order F T m N s hN (.inr ⟨h, hm, hs⟩) x
        ((mem_rootSet_iff s N x).mp hx)).2.1
      rw [he, one_mul] at hdiv
      omega

end GL3LLC.BoundaryOcticInertia
