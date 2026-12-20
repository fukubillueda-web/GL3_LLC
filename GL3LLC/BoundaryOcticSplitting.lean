import GL3LLC.BoundaryOcticGalois
import GL3LLC.BoundaryOcticInertia
import GL3LLC.BoundaryOcticZero
import GL3LLC.BoundaryCompositum

/-!
# The actual tame splitting field of the boundary octic

The field is realized by the polynomial splitting field with the
extended valuation. For a nonzero middle coefficient we compute the
Galois group from the ratios of leading roots. For a zero coefficient
we use the tower of quadratic extensions.
-/

open Polynomial LanglandsFirstMainLemma
namespace GL3LLC.BoundaryOctic
open BoundaryOcticOrder BoundaryOcticGalois BoundaryTameSplittingCompletion2

variable (F T : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CharP (ResidueField F) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) ∧
    ¬ CubicParameter.BoundaryRoot (m := m) h N s hN ϖ hϖ)

section Valued

variable [Field T] [Algebra F T] [Module.Finite F T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [ValuativeExtension F T]
  [IsSplittingField F T (integralBoundaryOctic s N)]

omit [CharZero F] [Module.Finite F T] [IsSplittingField F T (integralBoundaryOctic s N)] in
include F in
theorem residue_three : CharP (ResidueField T) 3 := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  rw [← ringChar.eq (ResidueField F) 3, Algebra.ringChar_eq (ResidueField F) (ResidueField T)]
  exact ringChar.charP _

include hs in
/-- The ramification index and the degree divide four and eight,
respectively. The nonzero coefficient forces a cyclic quartic. -/
theorem degree_bounds :
    IsGalois F T ∧ Module.finrank F T ∣ 8 ∧ ramificationIndex F T ∣ 4 ∧
    4 ∣ ramificationIndex F T * m ∧
    (∀ h : ℕ, m = 2*h → ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) →
      Module.finrank F T = 4 ∧ IsCyclic Gal(T/F) ∧
      (Even h → ramificationIndex F T = 1 ∧ residueDegree F T = 4) ∧
      (Odd h → ramificationIndex F T = 2 ∧ residueDegree F T = 2)) := by
  have hcases : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) := by
    rcases hs with h | ⟨h,a,b,_⟩
    · exact .inl h
    · exact .inr ⟨h,a,b⟩
  letI : IsGalois F T := IsGalois.of_separable_splitting_field
    (BoundaryOcticOrder.separable F m N s hN hcases)
  obtain ⟨x,hx⟩ := exists_root F T N s
  have hd := (root_order F T m N s hN hcases x ((mem_rootSet_iff s N x).mp hx)).2.1
  refine ⟨inferInstance,?_⟩
  rcases hs with rfl | ⟨h,hm,ho,hn⟩
  · have hne : N ≠ 0 := (ord_ne_top_iff F).mp (by rw [hN]; simp)
    obtain ⟨a,b⟩ := BoundaryOcticZero.degree_and_ramification F T N hne
    exact ⟨a,b,hd,fun k _ ho => by
      rw [ord_zero] at ho
      exact (WithTop.coe_ne_top ho.symm).elim⟩
  letI : CharP (ResidueField T) 3 := residue_three F T
  obtain ⟨hdeg,hcy,g,_,hg,hmove⟩ := cyclic_four F T m h hm N s hN ho ϖ hϖ hn x hx
  have hpar := BoundaryOcticInertia.parity F T m h hm N s hN ho ϖ hϖ x hx hdeg
    ⟨g,hg⟩ ⟨_,g,hmove⟩
  have he : ramificationIndex F T ∣ 4 := by
    rw [← hdeg, finrank_eq_ramificationIndex_mul_residueDegree F T]
    exact dvd_mul_right _ _
  refine ⟨by rw [hdeg]; decide,he,hd,?_⟩
  intro k hk _
  have hkh : k = h := by omega
  subst k
  exact ⟨hdeg,hcy,hpar⟩

end Valued

include hs in
/-- The field and all its local structure are constructed, with
the degree, tameness and integrality of the new depth. -/
theorem boundary_tame_splitting :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsSplittingField F T (integralBoundaryOctic s N)),
      IsGalois F T ∧ (∃ i : ℕ, i ≤ 3 ∧ Module.finrank F T = 2^i) ∧
      ¬ 3 ∣ Module.finrank F T ∧ ¬ residueCharacteristic F ∣ ramificationIndex F T ∧
      ramificationIndex F T ∣ 4 ∧ 4 ∣ ramificationIndex F T * m ∧
      (∀ h : ℕ, m = 2*h → ord F s = ((-(h:ℤ):ℤ):WithTop ℤ) →
        Module.finrank F T = 4 ∧ IsCyclic Gal(T/F) ∧
        (Even h → ramificationIndex F T = 1 ∧ residueDegree F T = 4) ∧
        (Odd h → ramificationIndex F T = 2 ∧ residueDegree F T = 2)) := by
  let T := (integralBoundaryOctic s N).SplittingField
  letI : Module.Finite F T := IsSplittingField.finiteDimensional T (integralBoundaryOctic s N)
  obtain ⟨v,t,l,a⟩ := BoundaryCompositum.exists_local_structure F T
  obtain ⟨hg,hn,he,hd,hpar⟩ := degree_bounds F T m N s hN ϖ hϖ hs
  have hchar : residueCharacteristic F = 3 := ringChar.eq (ResidueField F) 3
  refine ⟨T,inferInstance,v,t,l,inferInstance,a,inferInstance,inferInstance,hg,
    (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hn,?_,?_,he,hd,hpar⟩
  · exact fun h => (by decide : ¬3 ∣ 8) (dvd_trans h hn)
  · rw [hchar]
    exact fun h => (by decide : ¬3 ∣ 4) (dvd_trans h he)

end GL3LLC.BoundaryOctic
