import GL3LLC.WeilPermutationBound

/-!
# Normality and tame restriction of wild inertia

Normality follows by transporting open subgroups of inertia by
conjugation. For restriction, for each wild element a suitable power of the
residue characteristic suffices to fix any prescribed finite subset
of the algebraic closure. To detect this on inseparable elements we
first pass to separable powers and then use a finite Galois quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open scoped Classical

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The inclusion of wild inertia in the Weil group. -/
def wildMap : wildInertia F →* W F :=
  (inertia F).subtype.comp (wildInertia F).subtype

theorem wildMap_injective : Function.Injective (wildMap F) :=
  (inertia F).subtype_injective.comp (wildInertia F).subtype_injective

instance wildMap_normal : (wildMap F).range.Normal where
  conj_mem x hx s := by
    obtain ⟨g,rfl⟩ := hx
    let c : MulAut (inertia F) := MulAut.conjNormal s
    refine ⟨⟨c g.val, ?_⟩,rfl⟩
    apply Subgroup.mem_iInf.mpr
    rintro ⟨N,hN,⟨S,hS⟩,hc⟩
    have ho : openInertia F (N.comap c.toMonoidHom) := by
      refine ⟨S.map (s⁻¹ : W F).val.toEquiv.toEmbedding, fun y hy => hS (c y) ?_⟩
      change small F S (s * y.val * s⁻¹)
      simpa only [inv_inv] using small_conj F s⁻¹ y.val S hy
    have hi : (N.comap c.toMonoidHom).index.Coprime (residueCharacteristic F) := by
      rw [Subgroup.index_comap_of_surjective N (f := c.toMonoidHom) c.surjective]
      exact hc
    exact (iInf_le (fun N : {N : Subgroup (inertia F) // N.Normal ∧ openInertia F N ∧
      N.index.Coprime (residueCharacteristic F)} => N.val)
      ⟨_,hN.comap c.toMonoidHom,ho,hi⟩) g.property

open IntermediateField in
/-- Each orbit of a wild element on the closure has prime-power length. -/
private theorem wild_fix_power (g : wildInertia F) (z : AlgebraicClosure F) :
    ∃ n : ℕ, (wildMap F g ^ residueCharacteristic F ^ n : W F).val z = z := by
  let K := separableClosure F (AlgebraicClosure F)
  let q := ringExpChar F
  letI : ExpChar (AlgebraicClosure F) q := by
    have heq : q = ringExpChar (AlgebraicClosure F) := by
      unfold q ringExpChar
      rw [Algebra.ringChar_eq F (AlgebraicClosure F)]
    rw [heq]
    exact ringExpChar.expChar _
  obtain ⟨k,y,hy⟩ := IsPurelyInseparable.pow_mem K q z
  let E := F⟮y⟯
  letI : Module.Finite F E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let L := normalClosure F E K
  let j : L →ₐ[F] AlgebraicClosure F := K.val.comp L.val
  let t : L := ⟨y, E.le_normalClosure (mem_adjoin_simple_self F y)⟩
  let H := (wildInertia F).map ((projection F L j).comp (inertia F).subtype)
  let a : H := ⟨projection F L j (wildMap F g),g.val,g.property,rfl⟩
  obtain ⟨n,hn⟩ := (wild_projection F L j).2 a
  have he : projection F L j (wildMap F g ^ residueCharacteristic F ^ n) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val hn
  have ht := projection_apply F L j (wildMap F g ^ residueCharacteristic F ^ n) t
  rw [he, AlgEquiv.one_apply] at ht
  refine ⟨n, iterateFrobenius_inj (AlgebraicClosure F) q k ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy]
  exact ht.symm

private theorem fixed_pow (g : W F) (z : AlgebraicClosure F) (h : g.val z = z) (n : ℕ) :
    (g^n : W F).val z = z := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (g^n : W F).val (g.val z) = z
    rw [h, ih]

/-- A single power of the residue characteristic suffices for all the
points defining a given open subgroup of inertia. -/
theorem wild_power_small (g : wildInertia F) (S : Finset (AlgebraicClosure F)) :
    ∃ k : ℕ, small F S (wildMap F g ^ (residueCharacteristic F ^ k : ℕ)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [pow_zero, pow_one]; exact g.val.property⟩
  | @insert z S _ ih =>
    obtain ⟨n, hn⟩ := wild_fix_power F g z
    obtain ⟨k, hk⟩ := ih
    refine ⟨n+k, ?_, ?_⟩
    · exact ((mem_inertia F _).mp ((inertia F).pow_mem g.val.property _)).1
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [pow_add, pow_mul]
      exact fixed_pow F _ _ hn _
    · rw [add_comm n k, pow_add, pow_mul]
      exact fixed_pow F _ _ (hk.2 y hy) _

/-- Conversely, arbitrarily small prime powers force trivial image in
each open normal quotient of order prime to the residue characteristic. -/
theorem mem_wild_of_power_small (g : inertia F)
    (hg : ∀ S, ∃ k : ℕ, small F S (g.val ^ (residueCharacteristic F ^ k : ℕ))) :
    g ∈ wildInertia F := by
  apply Subgroup.mem_iInf.mpr
  rintro ⟨N,hN,⟨S,hS⟩,hc⟩
  letI := hN
  obtain ⟨k,hk⟩ := hg S
  have hm : g ^ (residueCharacteristic F ^ k : ℕ) ∈ N := hS _ hk
  let a : inertia F ⧸ N := QuotientGroup.mk g
  have ha : a ^ (residueCharacteristic F ^ k : ℕ) = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hm
  rw [Subgroup.index_eq_card] at hc
  have heq : orderOf a = 1 :=
    (Nat.Coprime.of_dvd_left (orderOf_dvd_natCard a) (hc.pow_right k)).eq_one_of_dvd
      (orderOf_dvd_of_pow_eq_one ha)
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp heq)

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- The inertia criterion transports in both directions under the chosen
identification of algebraic closures. -/
theorem small_of_inclusion (S : Finset (AlgebraicClosure T)) (h : W T)
    (hs : small F (S.map (closureEquiv F T).toEquiv.toEmbedding) (inclusion F T h)) :
    small T S h := by
  let σ := closureEquiv F T
  have hfix (z : AlgebraicClosure T) (hz : (inclusion F T h).val (σ z) = σ z) :
      h.val z = z := σ.injective ((inclusion_apply F T h z).symm.trans hz)
  constructor
  · rintro z ⟨n, hn, hz⟩
    apply hfix
    apply hs.1
    have hchar : residueCharacteristic F = residueCharacteristic T := by
      letI := (extensionResidueMap F T).toAlgebra
      exact Algebra.ringChar_eq _ _
    exact ⟨n, hchar.symm ▸ hn, by rw [← map_pow, hz, map_one]⟩
  · intro z hz
    exact hfix z (hs.2 _ (Finset.mem_map.mpr ⟨z,hz,rfl⟩))

/-- Wild inertia of a finite separable extension is the inverse image
of wild inertia of the base. -/
theorem inclusion_mem_wild_iff (h : W T) :
    inclusion F T h ∈ (wildMap F).range ↔ h ∈ (wildMap T).range := by
  have hchar : residueCharacteristic F = residueCharacteristic T := by
    letI := (extensionResidueMap F T).toAlgebra
    exact Algebra.ringChar_eq _ _
  constructor
  · rintro ⟨g,hg⟩
    have hi : h ∈ inertia T := small_of_inclusion F T ∅ h (by
      rw [← hg, Finset.map_empty]
      exact g.val.property)
    refine ⟨⟨⟨h,hi⟩,mem_wild_of_power_small T _ ?_⟩,rfl⟩
    intro S
    obtain ⟨n,hn⟩ := wild_power_small F g (S.map (closureEquiv F T).toEquiv.toEmbedding)
    refine ⟨n, small_of_inclusion F T S _ ?_⟩
    change small F _ (inclusion F T (h ^ (residueCharacteristic T ^ n : ℕ)))
    rw [map_pow, ← hg, ← hchar]
    exact hn
  · rintro ⟨g,rfl⟩
    have hi : inclusion F T (wildMap T g) ∈ inertia F := small_inclusion F T ∅ _ (by
      rw [Finset.map_empty]
      exact g.val.property)
    refine ⟨⟨⟨_,hi⟩,mem_wild_of_power_small F _ ?_⟩,rfl⟩
    intro S
    obtain ⟨n,hn⟩ := wild_power_small T g (S.map (closureEquiv F T).symm.toEquiv.toEmbedding)
    refine ⟨n,?_⟩
    change small F S ((inclusion F T (wildMap T g)) ^ (residueCharacteristic F ^ n : ℕ))
    rw [← map_pow, hchar]
    exact small_inclusion F T S _ hn

variable (ht : ¬ residueCharacteristic F ∣ Module.finrank F T)

include ht

/-- Wild inertia fixes the chosen point when the degree is prime to the residue characteristic. -/
theorem wildMap_le_inclusion : (wildMap F).range ≤ (inclusion F T).range := by
  rintro _ ⟨g,rfl⟩
  exact (stabilizer_base F T _).mp (wild_fixes_points F T ht g.val g.property _)

/-- A wild element of the base lifts to a wild element upstairs. -/
theorem wildMap_lift (g : wildInertia F) :
    ∃ h : wildInertia T, inclusion F T (wildMap T h) = wildMap F g := by
  obtain ⟨t,ht'⟩ := wildMap_le_inclusion F T ht (show wildMap F g ∈ (wildMap F).range from
    ⟨g,rfl⟩)
  obtain ⟨h,rfl⟩ := (inclusion_mem_wild_iff F T t).mp ⟨g,ht'.symm⟩
  exact ⟨h,ht'⟩

/-- Equality of wild inertia images for extensions of degree prime to the residue characteristic. -/
theorem wildMap_range_eq :
    (wildMap T).range.map (inclusion F T) = (wildMap F).range := by
  apply le_antisymm
  · rintro _ ⟨h,hh,rfl⟩
    exact (inclusion_mem_wild_iff F T h).mpr hh
  · rintro _ ⟨g,rfl⟩
    obtain ⟨h,hh⟩ := wildMap_lift F T ht g
    exact ⟨_,⟨h,rfl⟩,hh⟩

end
end GL3LLC.LocalWeil
