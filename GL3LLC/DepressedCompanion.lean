import GL3LLC.StrictCoordinates

/-!
# A nearby companion matrix for a depressed cubic

Only the image of the last power in the parameter basis changes. The
valuation bound on each power separately puts this correction in the
required layer when written in the uniformizer basis.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet Section17IwahoriPowers CubicIwahoriBasis

variable {F : Type} [Field F]

private theorem companion_cubic {V : Type} [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (L : Module.End F V) (s₀ N : F)
    (h0 : L (b 0) = b 1) (h1 : L (b 1) = b 2)
    (h2 : L (b 2) = N • b 0 - s₀ • b 1) :
    L^3 + algebraMap F (Module.End F V) s₀ * L = algebraMap F (Module.End F V) N := by
  rw [show L^3 = L * (L*L) by rw [pow_succ', pow_two]]
  apply b.ext
  intro i
  change L (L (L (b i))) + s₀ • L (b i) = N • b i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp only [h0, h1, h2, map_sub, map_smul, sub_add_cancel]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} (A : CubicParameter F m) (hp : ¬ 3 ∣ m)

private theorem matrix_depth (L : Module.End F A.E) (r : ℤ)
    (hL : ∀ d : ℤ, ∀ x ∈ lattice A.E d, L x ∈ lattice A.E (r+d)) :
    InIwahoriPower F r
      (LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer) L) := by
  intro i j
  let b := basis F A.E A.degree A.res A.pi A.uniformizer
  have hj : b j ∈ lattice A.E (2 - (j.val : ℤ)) :=
    (mem_lattice A.E).mpr (ord_basis F A.E A.degree A.res A.pi A.uniformizer j).ge
  have h := (mem_lattice_iff F A.E A.degree A.res A.pi A.uniformizer _ _).mp
    (hL _ _ hj) i
  rw [LinearMap.toMatrixAlgEquiv_apply, show entryDepth r i j =
    (r + (2 - (j.val : ℤ)) + i.val) / 3 by unfold entryDepth; omega]
  exact h

include hp in
private theorem parameter_basis :
    ∃ b : Module.Basis (Fin 3) F A.E, ∀ i, b i = A.β ^ i.val := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral A.β)
    (CubicMinimalGenerator.adjoin_eq_top F A.E A.degree A.res m hp A.β A.order)
  refine ⟨p.basis.reindex (finCongr (p.finrank.symm.trans A.degree)), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

include hp in
/-- Replacing the last column by the coefficients of a depressed cubic
changes the multiplication matrix only in the prescribed Iwahori layer. -/
theorem companion_change (s t : F)
    (hrel : A.β^3 + algebraMap F A.E s * A.β - algebraMap F A.E t * A.β^2 =
      algebraMap F A.E (Algebra.norm F A.β))
    (s₀ : F) (r : ℤ) (ht : algebraMap F A.E t ∈ lattice A.E r)
    (hsd : algebraMap F A.E (s-s₀) ∈ lattice A.E (r-m)) :
    ∃ B : Mat F, InIwahoriPower F r (B - A.matrix) ∧
      B^3 + algebraMap F (Mat F) s₀ * B = algebraMap F (Mat F) (Algebra.norm F A.β) ∧
      (t = 0 → (B - A.matrix)^2 = 0) := by
  obtain ⟨b, hb⟩ := A.parameter_basis hp
  let c := algebraMap F A.E (s-s₀) / A.β - algebraMap F A.E t
  have hc : c ∈ lattice A.E r := by
    apply sub_mem_lattice A.E _ ht
    rw [div_mem_lattice_iff A.E _ _ (-(m : ℤ)) r A.order, neg_add_eq_sub]
    exact hsd
  let C := (b.coord 2).smulRight (A.β^2 * c)
  let L : Module.End F A.E := Algebra.lmul F A.E A.β + C
  let T := LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)
  refine ⟨T L, ?_, ?_, ?_⟩
  · change InIwahoriPower F r (T (Algebra.lmul F A.E A.β + C) - T (Algebra.lmul F A.E A.β))
    rw [map_add, add_sub_cancel_left]
    apply A.matrix_depth
    intro d x hx
    have hsum : (∑ i : Fin 3, b.repr x i • A.β ^ i.val) = x := by
      simpa only [hb] using b.sum_repr x
    have hlast : b.repr x 2 • A.β^2 ∈ lattice A.E d :=
      StrictLayerTransfer.terms_mem F A.E A.degree A.res m hp A.β A.order
        (fun i => b.repr x i) d (hsum.symm ▸ hx) 2
    change b.repr x 2 • (A.β^2 * c) ∈ lattice A.E (r+d)
    rw [← smul_mul_assoc, mul_comm]
    exact mul_mem_lattice A.E hc hlast
  · have hL (i : Fin 3) : L (b i) = A.β * b i + (b.repr (b i) 2) • (A.β^2 * c) := rfl
    have h0 : L (b 0) = b 1 := by
      rw [hL, Module.Basis.repr_self]
      simp [hb]
    have h1 : L (b 1) = b 2 := by
      rw [hL, Module.Basis.repr_self]
      simp [hb, pow_two]
    have h2 : L (b 2) = (Algebra.norm F A.β) • b 0 - s₀ • b 1 := by
      have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
      rw [hL, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul, hb, hb, hb,
        Algebra.smul_def, Algebra.smul_def, ← hrel]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, c, map_sub]
      field_simp
      ring
    have he := congrArg T (companion_cubic b L s₀ (Algebra.norm F A.β) h0 h1 h2)
    rwa [map_add, map_pow, map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at he
  · intro ht0
    change (T (Algebra.lmul F A.E A.β + C) - T (Algebra.lmul F A.E A.β))^2 = 0
    rw [map_add, add_sub_cancel_left, ← map_pow]
    have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; exact WithTop.coe_ne_top)
    have hc' : A.β^2 * c = (s-s₀) • b 1 := by
      simp only [c, ht0, map_zero, sub_zero, Algebra.smul_def, hb, Fin.val_one, pow_one]
      field_simp
    have hkill : C (b 1) = 0 := by
      change b.repr (b 1) 2 • (A.β^2*c) = 0
      simp [Module.Basis.repr_self]
    have hsq : C^2 = 0 := by
      rw [pow_two]
      ext x
      change C (b.repr x 2 • (A.β^2*c)) = 0
      rw [hc', map_smul, map_smul, hkill, smul_zero, smul_zero]
    rw [hsq, map_zero]

include hp in
/-- Replacing the last column by the coefficients of a depressed cubic
changes the multiplication matrix only in the prescribed Iwahori layer. -/
theorem depressed_companion (s t : F)
    (hrel : A.β^3 + algebraMap F A.E s * A.β - algebraMap F A.E t * A.β^2 =
      algebraMap F A.E (Algebra.norm F A.β))
    (s₀ : F) (r : ℤ) (ht : algebraMap F A.E t ∈ lattice A.E r)
    (hsd : algebraMap F A.E (s-s₀) ∈ lattice A.E (r-m)) :
    ∃ B : Mat F, InIwahoriPower F r (B - A.matrix) ∧
      B^3 + algebraMap F (Mat F) s₀ * B = algebraMap F (Mat F) (Algebra.norm F A.β) := by
  obtain ⟨B, hB, heq, _⟩ := A.companion_change hp s t hrel s₀ r ht hsd
  exact ⟨B, hB, heq⟩

end GL3LLC.CubicParameter
