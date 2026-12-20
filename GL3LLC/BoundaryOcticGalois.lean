import GL3LLC.BoundaryOcticDigits
import GL3LLC.BoundaryResidueAction
import GL3LLC.BoundaryOcticRatios
import GL3LLC.MixedBoundaryComparison

/-!
# Galois group of the boundary octic with nonzero middle coefficient

Fix a root x. The initial class of g(x)/x is a crossed homomorphism.
Its square records the permutation of the two conjugate squares.
The signed difference identity on the residue roots shows that a
Frobenius lift squares to negation. Fixing x forces all other roots to
be fixed as well, so the four possibilities exhaust the Galois group.
-/

open Polynomial LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticGalois

open BoundaryOcticOrder BoundaryOcticDigits BoundaryOcticRatios BoundaryResidueAction
open BoundaryTameSplittingCompletion2 CubicTwistResidue

section Crossed

variable {G k K : Type*} [Group G] [Finite G] [Field k] [Field K] [Algebra k K]
  [Fintype k] [Finite K] [CharP k 3] [CharP K 3]

/-- A faithful ratio with a quadratic projective orbit has exactly
four values. The sign of the square rules out a split extension. -/
theorem crossed_four (S N : k) (hN : N ≠ 0) (hno : ∀ x : k, x^4 - S*x^3 + N^2 ≠ 0)
    (u : K) (hu : u^4 + (algebraMap k K S)^3 * u + (algebraMap k K N)^2 = 0)
    (τ : G →* Gal(K/k)) (z : G → K) (h1 : z 1 = 1)
    (hc : ∀ a b, z (a*b) = τ a (z b) * z a)
    (hsq : ∀ a, z a ^ 2 * u = τ a u) (hker : ∀ a, z a = 1 → a = 1)
    (g : G) (hg : τ g = FiniteField.frobeniusAlgEquivOfAlgebraic k K) :
    τ g u ≠ u ∧ z (g^2) = -1 ∧ orderOf g = 4 ∧ Nat.card G = 4 ∧ IsCyclic G := by
  have hu0 := root_ne_zero S N hN u hu
  have hinj : Function.Injective z := by
    intro a b hab
    have he : z (a⁻¹*b) = 1 := by
      rw [hc, ← hab, ← hc, inv_mul_cancel, h1]
    exact inv_mul_eq_one.mp (hker _ he)
  have hne : τ g u ≠ u := by rw [hg]; exact (frobenius_pair S N hN hno u hu).1
  have h2 : z (g^2) = -1 := by
    rw [pow_two, hc]
    exact ratio_mul_of_ne S N hN hno u hu (z g) (τ g) hne (hsq g)
  have h3 : z (g^3) = -z g := by
    rw [show (3:ℕ) = 2+1 by rfl, pow_succ', hc, h2, map_neg, map_one, neg_one_mul]
  have h4 : g^4 = 1 := by
    apply hker
    rw [show (4:ℕ) = 2+2 by rfl, pow_add, hc, h2, map_neg, map_one, neg_mul_neg, one_mul]
  have h2' : g^2 ≠ 1 := by
    intro he
    have hz : (2:K) = 0 := by rw [he,h1] at h2; linear_combination h2
    have h3z : (3:K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (show (1:K) = 0 by linear_combination h3z - hz)
  have ho : orderOf g = 4 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) h4
    intro p hp hd
    have he : p = 2 := by
      have := hp.two_le
      have := Nat.le_of_dvd (by decide) hd
      interval_cases p <;> first | rfl | contradiction
    subst p
    exact h2'
  have hall (a : G) : a ∈ Subgroup.zpowers g := by
    rcases root_action S N hN hno u hu (τ a) with ha | ha
    · have hh : z a ^ 2 = (1:K)^2 := mul_right_cancel₀ hu0 (by rw [hsq,ha,one_pow,one_mul])
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh | hh
      · rw [hker _ hh]
        exact (Subgroup.zpowers g).one_mem
      · rw [hinj (hh.trans h2.symm)]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · have hh : z a ^ 2 = z g ^ 2 := mul_right_cancel₀ hu0 (by rw [hsq,hsq,hg,ha])
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh | hh
      · rw [hinj hh]
        exact Subgroup.mem_zpowers _
      · rw [hinj (hh.trans h3.symm)]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hcG := orderOf_eq_card_of_forall_mem_zpowers hall
  exact ⟨hne,h2,ho,hcG.symm.trans ho,isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g,hcG⟩⟩

end Crossed


variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  (m h : ℕ) (hm : m = 2*h) (N s : F)
  (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ)) (hs : ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (hno : ¬ CubicParameter.BoundaryRoot (m := m) h N s hN ϖ hϖ)
  (x : T) (hx : x ∈ (integralBoundaryOctic s N).rootSet T)

local notation "p₈" => integralBoundaryOctic s N
local notation "D" => squareDigit F T m h hm N s hN hs ϖ hϖ
local notation "Z" => ratioDigit F T m h hm N s hN hs
local notation "S₀" => residueMap F (leadingUnit F ϖ hϖ h s hs)
local notation "B₀" => residueMap F (leadingUnit F ϖ hϖ m N hN)

omit [Module.Finite F T] [ValuativeExtension F T] [ValuativeRel F] [ValuativeRel T]
  [TopologicalSpace F] [TopologicalSpace T] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField T] in
include hx in
theorem root_conjugate (g : Gal(T/F)) : g x ∈ (p₈).rootSet T := by
  rw [mem_rootSet_iff] at hx ⊢
  simpa only [map_add, map_mul, map_pow, g.commutes, map_zero] using congrArg g hx

omit [Module.Finite F T] [ValuativeExtension F T] [ValuativeRel F] [ValuativeRel T]
  [TopologicalSpace F] [TopologicalSpace T] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField T] in
theorem exists_root [IsSplittingField F T (integralBoundaryOctic s N)] :
    ∃ x : T, x ∈ (p₈).rootSet T := by
  have hdeg : ((p₈).map (algebraMap F T)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree (octic_monic s N).ne_zero, octic_natDegree]
    decide
  obtain ⟨x,hx⟩ := (IsSplittingField.splits T (p₈)).exists_eval_eq_zero hdeg
  exact ⟨x,(mem_rootSet_of_ne (octic_monic s N).ne_zero).mpr
    (by rwa [← eval_map_algebraMap])⟩

include hm hN hs hx

include hϖ in
theorem square_action (g : Gal(T/F)) :
    action F T g (D x hx) = D (g x) (root_conjugate F T N s x hx g) := by
  rw [squareDigit, action_residue]
  symm
  apply squareDigit_eq
  change g (x^2 * (algebraMap F T (ϖ:F))^h) = _
  rw [map_mul, map_pow, map_pow, g.commutes]

theorem ratio_transport (y : T) (hy : y ∈ (p₈).rootSet T) (g : Gal(T/F)) :
    action F T g (Z x hx y hy) = Z (g x) (root_conjugate F T N s x hx g)
      (g y) (root_conjugate F T N s y hy g) := by
  rw [ratioDigit, action_residue]
  symm
  apply ratioDigit_eq
  exact map_div₀ g y x

noncomputable def ratio (g : Gal(T/F)) : ResidueField T :=
  Z x hx (g x) (root_conjugate F T N s x hx g)

local notation "δ" => ratio F T m h hm N s hN hs x hx

theorem ratio_mul (a b : Gal(T/F)) : δ (a*b) = action F T a (δ b) * δ a := by
  unfold ratio
  rw [ratio_transport, mul_comm, ratioDigit_mul]
  rfl

include hϖ in
theorem ratio_sq (g : Gal(T/F)) :
    δ g ^ 2 * D x hx = action F T g (D x hx) := by
  rw [square_action]
  exact ratioDigit_sq_mul F T m h hm N s hN hs ϖ hϖ x hx _ _

variable [CharP (ResidueField F) 3]

omit [Module.Finite F T] in
theorem ratio_neg (g : Gal(T/F)) (hg : δ g = -1) : g x = -x := by
  have hnx : -x ∈ (p₈).rootSet T := by
    rw [mem_rootSet_iff] at hx ⊢
    rw [show (-x)^8=x^8 by ring,neg_sq]
    exact hx
  have hn : Z x hx (-x) hnx = -1 := by
    rw [ratioDigit_eq F T m h hm N s hN hs x hx _ hnx (-1) (by
      rw [neg_div, div_self ((root_order F T m N s hN (.inr ⟨h,hm,hs⟩) x
        ((mem_rootSet_iff s N x).mp hx)).1)]
      simp),map_neg,map_one]
  exact (ratioDigit_eq_iff F T m h hm N s hN hs x hx _ (root_conjugate F T N s x hx g)
    _ hnx).mp (hg.trans hn.symm)


variable [IsSplittingField F T (integralBoundaryOctic s N)]
  [CharP (ResidueField T) 3]

include hϖ hno

omit hm hs hx hno [CharP (ResidueField F) 3] in
private theorem base_ne_zero : B₀ ≠ 0 := by
  intro hz
  have hm₀ : (leadingUnit F ϖ hϖ m N hN : F) ∈ lattice F 1 :=
    (residueMap_eq_zero_iff F _).mp hz
  change N * (ϖ:F)^m ∈ lattice F 1 at hm₀
  rw [mem_lattice, ord_mul, hN, ord_pow, ord_uniformizer F hϖ] at hm₀
  change ((1:ℤ):WithTop ℤ) ≤ ((-(m:ℤ):ℤ):WithTop ℤ) + m • ((1:ℤ):WithTop ℤ) at hm₀
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul] at hm₀
  omega

/-- Fixing the chosen leading class fixes every ratio and hence the
splitting field. -/
theorem ratio_kernel (g : Gal(T/F)) (hg : δ g = 1) : g = 1 := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  letI := residueFieldFintype F
  have hn : ∀ a : ResidueField F, a^4 - S₀*a^3 + B₀^2 ≠ 0 :=
    fun a h => hno ⟨leadingUnit F ϖ hϖ _ s hs,a,rfl,h⟩
  have hu : action F T g (D x hx) = D x hx := by
    rw [← ratio_sq, hg, one_pow, one_mul]
  have hfix (y : T) (hy : y ∈ (p₈).rootSet T) : g y = y := by
    have hfix' := @ratio_fixed_of_fixed (ResidueField F) (ResidueField T) _ _
      (extensionResidueMap F T).toAlgebra S₀ B₀ (base_ne_zero F m N hN ϖ hϖ) hn (D x hx)
      (squareDigit_equation F T m _ hm N s hN hs ϖ hϖ x hx) (D y hy)
      (squareDigit_equation F T m _ hm N s hN hs ϖ hϖ y hy) (Z x hx y hy)
      (ratioDigit_sq_mul F T m _ hm N s hN hs ϖ hϖ x hx y hy) _ _ _ _ (action F T g) hu
    rw [ratio_transport] at hfix'
    have h1 := ratioDigit_mul F T m _ hm N s hN hs x hx _ (root_conjugate F T N s x hx g)
      _ (root_conjugate F T N s y hy g)
    rw [hfix', show Z x hx _ (root_conjugate F T N s x hx g) = 1 from hg, one_mul] at h1
    exact (ratioDigit_eq_iff F T m _ hm N s hN hs x hx _ (root_conjugate F T N s y hy g)
      _ hy).mp h1.symm
  let E := AlgHom.equalizer g.toAlgHom (AlgHom.id F T)
  have he : ⊤ ≤ E := by
    rw [← IsSplittingField.adjoin_rootSet T (p₈)]
    exact Algebra.adjoin_le fun y hy => hfix y hy
  exact AlgEquiv.ext fun z => he (show z ∈ (⊤ : Subalgebra F T) from trivial)

/-- A lift of arithmetic Frobenius generates the Galois group and
its square negates the chosen octic root. -/
theorem cyclic_four [IsGalois F T] :
    Module.finrank F T = 4 ∧ IsCyclic Gal(T/F) ∧
    ∃ g : Gal(T/F), orderOf g = 4 ∧ g (g x) = -x ∧ action F T g (D x hx) ≠ D x hx := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  letI := residueFieldFintype F
  have hn : ∀ a : ResidueField F, a^4 - S₀*a^3 + B₀^2 ≠ 0 :=
    fun a h => hno ⟨leadingUnit F ϖ hϖ _ s hs,a,rfl,h⟩
  obtain ⟨g,hg⟩ := exists_frobenius F T
  have h1 : δ 1 = 1 := (ratioDigit_eq_one_iff F T m h hm N s hN hs x hx _
    (root_conjugate F T N s x hx 1)).mpr rfl
  obtain ⟨hmv,h2,ho,hcard,hcy⟩ := @crossed_four Gal(T/F) (ResidueField F)
    (ResidueField T) _ _ _ _ (extensionResidueMap F T).toAlgebra _ _ _ _ S₀ B₀ (base_ne_zero F m N hN ϖ hϖ) hn
    (D x hx) (squareDigit_equation F T m h hm N s hN hs ϖ hϖ x hx) (action F T) δ h1
    (ratio_mul F T m h hm N s hN hs x hx) (ratio_sq F T m h hm N s hN hs ϖ hϖ x hx)
    (ratio_kernel F T m h hm N s hN hs ϖ hϖ hno x hx) g hg
  rw [IsGalois.card_aut_eq_finrank] at hcard
  rw [pow_two] at h2
  exact ⟨hcard,hcy,g,ho,ratio_neg F T m h hm N s hN hs x hx (g*g) h2,hmv⟩

end GL3LLC.BoundaryOcticGalois
