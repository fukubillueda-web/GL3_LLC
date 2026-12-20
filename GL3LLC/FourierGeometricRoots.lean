import GL3LLC.BoundaryCompositum
import GL3LLC.FourierTameBranch

/-!
# Distinguished roots over the geometric local field

The valuation condition on a geometric point is written using integrality
over the base, so no choice of valuation on the algebraic closure enters
the statement. A finite field of definition for two candidate roots
suffices to apply the two local uniqueness theorems.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.Component

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Positive order on the algebraic closure. -/
def Positive (x : AlgebraicClosure F) : Prop :=
  x = 0 ∨ ¬ IsIntegral (ringOfIntegers F) x⁻¹

/-- On any finite field of definition this is the ordinary open unit disk. -/
theorem positive_iff (K : Type) [Field K] [Algebra F K] [Module.Finite F K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeExtension F K] (j : K →ₐ[F] AlgebraicClosure F) (x : K) :
    Positive F (j x) ↔ 0 < ord K x := by
  by_cases hx : x = 0
  · simp [Positive, hx]
  have hi : IsIntegral (ringOfIntegers F) (j x⁻¹) ↔ x⁻¹ ∈ ringOfIntegers K := by
    have h := isIntegral_algHom_iff (j.restrictScalars (ringOfIntegers F))
      j.injective (x := x⁻¹)
    letI := ringOfIntegers_isIntegralClosure F K
    refine h.trans ?_
    rw [IsIntegralClosure.isIntegral_iff (A := ringOfIntegers K)]
    exact ⟨by rintro ⟨y, hy⟩; rw [← hy]; exact y.property, fun hy => ⟨⟨_,hy⟩, rfl⟩⟩
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff K).mpr hx)
  rw [Positive, map_eq_zero_iff j j.injective, or_iff_right hx, ← map_inv₀, hi,
    ← mem_lattice_zero_iff, mem_lattice, ord_inv, ← hv,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_zero,
    WithTop.coe_le_coe, WithTop.coe_lt_coe]
  omega

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem positive_conj_iff (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (x : AlgebraicClosure F) : Positive F (g x) ↔ Positive F x := by
  rw [Positive, Positive, map_eq_zero_iff _ g.injective, ← map_inv₀]
  exact or_congr_right (not_congr (isIntegral_algEquiv (g.restrictScalars (ringOfIntegers F)) (x := x⁻¹)))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem positive_conj (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    {x : AlgebraicClosure F} (hx : Positive F x) : Positive F (g x) :=
  (positive_conj_iff F g x).mpr hx

private theorem local_pair (x y : AlgebraicClosure F) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (_ : Module.Finite F K)
      (_ : ValuativeRel K) (_ : TopologicalSpace K) (_ : IsNonarchimedeanLocalField K)
      (_ : ValuativeExtension F K) (u v : K), K.val u = x ∧ K.val v = y := by
  let S : Set (AlgebraicClosure F) := {x, y}
  haveI : Finite S := (Set.finite_singleton y).insert x |>.to_subtype
  let K := IntermediateField.adjoin F S
  haveI : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
    (S := S) fun z _ => Algebra.IsIntegral.isIntegral z
  obtain ⟨v,t,l,e⟩ := BoundaryCompositum.exists_local_structure F K
  exact ⟨K, inferInstance, v,t,l,e,
    ⟨x,IntermediateField.subset_adjoin F S (by simp [S])⟩,
    ⟨y,IntermediateField.subset_adjoin F S (by simp [S])⟩,rfl,rfl⟩

theorem positive_sub {x y : AlgebraicClosure F} (hx : Positive F x) (hy : Positive F y) :
    Positive F (x-y) := by
  obtain ⟨K,_,_,_,_,_,u,v,rfl,rfl⟩ := local_pair F x y
  rw [← map_sub, positive_iff F K]
  rw [positive_iff F K] at hx hy
  exact lt_of_lt_of_le (lt_min hx hy) (ord_sub _ _ _)

variable [CharP F 3]

/-- Tame powers separate geometric points congruent to one. -/
theorem rho_injective (n : ℕ) {x y : AlgebraicClosure F}
    (hx : Positive F (x-1)) (hy : Positive F (y-1))
    (he : x^(3*n+1) = y^(3*n+1)) : x = y := by
  obtain ⟨K,_,_,_,_,_,u,v,rfl,rfl⟩ := local_pair F x y
  rw [← map_one K.val, ← map_sub, positive_iff F K] at hx hy
  have he' : u^(3*n+1) = v^(3*n+1) := K.val.injective (by rwa [map_pow,map_pow])
  have hpos := hx.trans_le (TameBranch.pow_order (3*n+1) u hx)
  apply congrArg K.val
  exact (TameBranch.rho_unique n (u^(3*n+1)-1) hpos).unique
    ⟨by ring,hx⟩ ⟨by rw [← he']; ring,hy⟩

/-- The Artin–Schreier map is injective on the geometric open unit disk. -/
theorem as_injective {x y : AlgebraicClosure F}
    (hx : Positive F x) (hy : Positive F y)
    (he : x^3 - x = y^3 - y) : x = y := by
  obtain ⟨K,_,_,_,_,_,u,v,rfl,rfl⟩ := local_pair F x y
  rw [positive_iff F K] at hx hy
  have he' : u^3-u = v^3-v := K.val.injective (by rwa [map_sub,map_sub,map_pow,map_pow])
  have hpos : 0 < ord K (u^3-u) := by
    apply lt_of_lt_of_le _ (ord_sub K _ _)
    rw [ord_pow]
    exact lt_min (lt_of_lt_of_le hx (by
      simpa using nsmul_le_nsmul_left hx.le (show 1 ≤ (3 : ℕ) by decide))) hx
  apply congrArg K.val
  exact (TameBranch.as_unique _ hpos).unique ⟨rfl,hx⟩ ⟨he'.symm,hy⟩

/-- The distinguished root exists already over any local field of definition. -/
theorem rho_unique (n : ℕ) {η : AlgebraicClosure F} (hη : Positive F η) :
    ∃! ρ : AlgebraicClosure F, ρ^(3*n+1) = 1+η ∧ Positive F (ρ-1) := by
  obtain ⟨K,_,_,_,_,_,u,_,rfl,_⟩ := local_pair F η η
  obtain ⟨r,he,hr⟩ := (TameBranch.rho_unique n u ((positive_iff F K K.val u).mp hη)).exists
  have hs : (K.val r)^(3*n+1) = 1+K.val u := by rw [← map_pow, he, map_add, map_one]
  have ht : Positive F (K.val r-1) := by rw [← map_one K.val, ← map_sub, positive_iff F K]; exact hr
  exact ⟨K.val r, ⟨hs,ht⟩, fun _ h => rho_injective F n h.2 ht (h.1.trans hs.symm)⟩

theorem as_unique {d : AlgebraicClosure F} (hd : Positive F d) :
    ∃! z : AlgebraicClosure F, z^3-z = d ∧ Positive F z := by
  obtain ⟨K,_,_,_,_,_,u,_,rfl,_⟩ := local_pair F d d
  obtain ⟨r,he,hr⟩ := (TameBranch.as_unique u ((positive_iff F K K.val u).mp hd)).exists
  have hs : (K.val r)^3-K.val r = K.val u := by rw [← map_pow, ← map_sub, he]
  have ht := (positive_iff F K K.val r).mpr hr
  exact ⟨K.val r, ⟨hs,ht⟩, fun _ h => as_injective F h.2 ht (h.1.trans hs.symm)⟩

end GL3LLC.Fourier.Component
