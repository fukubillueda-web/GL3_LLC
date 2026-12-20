import GL3LLC.LaurentExtension
import GL3LLC.LaurentWittLift

/-!
# Finite extensions of the Laurent coefficient field

Changing constants acts coefficientwise and fixes the parameter. A
basis of the constant field spans the resulting Laurent extension,
and every automorphism of the constants lifts coefficientwise. These
bounds agree, giving the degree and the full Galois group.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LaurentConstants

open HahnSeries WittPolar Fourier

noncomputable section

variable {k K : Type} [Field k] [Field K] (f : k →+* K)

/-- The coefficient field degree with scalar action specified by f. -/
abbrev constDegree : ℕ := letI := f.toAlgebra; Module.finrank k K

@[simp] theorem constDegree_algebraMap [Algebra k K] :
    constDegree (algebraMap k K) = Module.finrank k K := by
  unfold constDegree
  rw [toAlgebra_algebraMap]

/-- The target Laurent field with the indicated extension of constants. -/
def Extension (_ : k →+* K) := K⸨X⸩

theorem map_single (i : ℤ) (c : k) :
    WittLift.map f (single i c) = single i (f c) := by
  ext j
  rw [WittLift.map_coeff, coeff_single, coeff_single]
  split <;> simp

theorem map_order (x : k⸨X⸩) : (WittLift.map f x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hz : WittLift.map f x ≠ 0 := (map_ne_zero_iff _ (WittLift.map f).injective).mpr hx
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    rw [WittLift.map_coeff, map_ne_zero_iff f f.injective]
    exact coeff_order_eq_zero.not.mpr hx
  apply order_le_of_coeff_ne_zero
  rw [← map_ne_zero_iff f f.injective, ← WittLift.map_coeff]
  exact coeff_order_eq_zero.not.mpr hz

namespace Extension

instance field : Field (Extension f) := inferInstanceAs (Field K⸨X⸩)
instance valuation : ValuativeRel (Extension f) := inferInstanceAs (ValuativeRel K⸨X⸩)
instance topology : TopologicalSpace (Extension f) := inferInstanceAs (TopologicalSpace K⸨X⸩)
instance localField [Finite K] : IsNonarchimedeanLocalField (Extension f) :=
  inferInstanceAs (IsNonarchimedeanLocalField K⸨X⸩)
instance char (p : ℕ) [CharP K p] : CharP (Extension f) p :=
  inferInstanceAs (CharP K⸨X⸩ p)

def identify : K⸨X⸩ ≃+* Extension f := RingEquiv.refl _

instance algebra : Algebra k⸨X⸩ (Extension f) :=
  ((identify f).toRingHom.comp (WittLift.map f)).toAlgebra

theorem algebraMap_apply (x : k⸨X⸩) :
    algebraMap k⸨X⸩ (Extension f) x = identify f (WittLift.map f x) := rfl

theorem algebraMap_single (i : ℤ) (c : k) :
    algebraMap k⸨X⸩ (Extension f) (single i c) = identify f (single i (f c)) := by
  rw [algebraMap_apply, map_single]

theorem parameter :
    algebraMap k⸨X⸩ (Extension f) (single 1 1) = identify f (single 1 1) := by
  rw [algebraMap_single, map_one]

@[simp] theorem order_identify [Finite K] (x : K⸨X⸩) :
    ord (Extension f) (identify f x) = ord K⸨X⸩ x := rfl

theorem ord_algebraMap_apply [Finite k] [Finite K] (x : k⸨X⸩) :
    ord (Extension f) (algebraMap k⸨X⸩ (Extension f) x) = ord k⸨X⸩ x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [algebraMap_apply, order_identify, ord_laurent hx,
    ord_laurent ((map_ne_zero_iff _ (WittLift.map f).injective).mpr hx), map_order]

instance extendsValuation [Finite k] [Finite K] : ValuativeExtension k⸨X⸩ (Extension f) where
  vle_iff_vle a b := by
    rw [← ord_le_ord_iff, ← ord_le_ord_iff, ord_algebraMap_apply, ord_algebraMap_apply]

private def expansion {d : ℕ} (b : Fin d → K) :
    (Fin d → k⸨X⸩) →ₗ[k⸨X⸩] Extension f where
  toFun c := ∑ i, c i • identify f (single 0 (b i))
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

/-- Expand each coefficient on the same finite basis. The support of
each coordinate series is contained in that of the original series. -/
private theorem exists_expansion [Finite K] :
    ∃ b : Fin (constDegree f) → K, Function.Surjective (expansion f b) := by
  letI := f.toAlgebra
  let b := Module.finBasis k K
  refine ⟨b, ?_⟩
  intro z
  let x := (identify f).symm z
  refine ⟨fun i => x.map (b.coord i), ?_⟩
  change (∑ i, x.map (b.coord i) • identify f (single 0 (b i))) = z
  apply (identify f).symm.injective
  simp only [Algebra.smul_def, algebraMap_apply, map_sum, map_mul,
    RingEquiv.symm_apply_apply]
  ext j
  rw [coeff_sum]
  simp only [coeff_mul_single_zero, WittLift.map_coeff, map_coeff, Module.Basis.coord_apply]
  simpa only [Algebra.smul_def] using! b.sum_repr (x.coeff j)

instance finite [Finite K] : Module.Finite k⸨X⸩ (Extension f) := by
  obtain ⟨b, hb⟩ := exists_expansion f
  exact Module.Finite.of_surjective (expansion f b) hb

private theorem degree_le [Finite K] : Module.finrank k⸨X⸩ (Extension f) ≤ constDegree f := by
  obtain ⟨b, hb⟩ := exists_expansion f
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective hb

/-- Automorphisms of the constants, with the given scalar action. -/
abbrev constantsAut := letI := f.toAlgebra; K ≃ₐ[k] K

def coeffAut (σ : constantsAut f) : K →+* K :=
  letI := f.toAlgebra
  σ.toRingEquiv.toRingHom

/-- Act coefficientwise, fixing the Laurent parameter. -/
def liftAut (σ : constantsAut f) : Extension f ≃ₐ[k⸨X⸩] Extension f :=
  letI := f.toAlgebra
  { toFun x := identify f (WittLift.map σ.toRingEquiv.toRingHom ((identify f).symm x))
    invFun x := identify f (WittLift.map σ.symm.toRingEquiv.toRingHom ((identify f).symm x))
    left_inv x := by
      apply (identify f).symm.injective
      ext j
      simp
    right_inv x := by
      apply (identify f).symm.injective
      ext j
      simp
    map_mul' _ _ := by simp
    map_add' _ _ := by simp
    commutes' x := by
      rw [algebraMap_apply, RingEquiv.symm_apply_apply]
      apply congrArg (identify f)
      apply HahnSeries.ext
      funext j
      rw [WittLift.map_coeff, WittLift.map_coeff]
      exact σ.commutes _ }

@[simp] theorem liftAut_apply (σ : constantsAut f) (x : K⸨X⸩) :
    liftAut f σ (identify f x) = identify f (WittLift.map (coeffAut f σ) x) := rfl

theorem liftAut_injective : Function.Injective (liftAut f) := by
  intro σ τ h
  letI := f.toAlgebra
  apply AlgEquiv.ext
  intro x
  have he := congrArg (fun g : Extension f ≃ₐ[k⸨X⸩] Extension f =>
    ((identify f).symm (g (identify f (single 0 x)))).coeff 0) h
  simpa only [liftAut_apply, RingEquiv.symm_apply_apply, WittLift.map_coeff, coeff_single_same]
    using! he

variable [Finite K]

private theorem aut_card_ge :
    constDegree f ≤ Nat.card (Extension f ≃ₐ[k⸨X⸩] Extension f) := by
  letI := f.toAlgebra
  exact (IsGalois.card_aut_eq_finrank k K).symm.le.trans
    (Nat.card_le_card_of_injective _ (liftAut_injective f))

private theorem aut_card_le :
    Nat.card (Extension f ≃ₐ[k⸨X⸩] Extension f) ≤ Module.finrank k⸨X⸩ (Extension f) := by
  rw [Nat.card_congr (algEquivEquivAlgHom k⸨X⸩ (Extension f)).toEquiv]
  exact card_algHom_le_finrank _ _ _

theorem degree : Module.finrank k⸨X⸩ (Extension f) = constDegree f :=
  le_antisymm (degree_le f) ((aut_card_ge f).trans (aut_card_le f))

instance galois : IsGalois k⸨X⸩ (Extension f) :=
  IsGalois.of_card_aut_eq_finrank _ _
    (le_antisymm (aut_card_le f) ((degree_le f).trans (aut_card_ge f)))

theorem ramification [Finite k] : ramificationIndex k⸨X⸩ (Extension f) = 1 := by
  have hh := ord_algebraMap k⸨X⸩ (Extension f) (single 1 1)
  rw [ord_algebraMap_apply, laurent_ord_monomial, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, mul_one] at hh
  omega

theorem residue [Finite k] : residueDegree k⸨X⸩ (Extension f) = constDegree f := by
  have h := finrank_eq_ramificationIndex_mul_residueDegree k⸨X⸩ (Extension f)
  rw [degree, ramification, one_mul] at h
  exact h.symm

theorem norm_parameter :
    Algebra.norm k⸨X⸩ (identify f (single 1 1)) = (single 1 1 : k⸨X⸩) ^ constDegree f := by
  rw [← parameter, Algebra.norm_algebraMap, degree]

theorem liftAut_bijective : Function.Bijective (liftAut f) := by
  letI := f.toAlgebra
  let g : (K ≃ₐ[k] K) → (Extension f ≃ₐ[k⸨X⸩] Extension f) := liftAut f
  refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨liftAut_injective f, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, degree]

/-- Every automorphism is given by its action on the constants. -/
def autEquiv : constantsAut f ≃ (Extension f ≃ₐ[k⸨X⸩] Extension f) :=
  Equiv.ofBijective _ (liftAut_bijective f)

@[simp] theorem autEquiv_apply (σ : constantsAut f) : autEquiv f σ = liftAut f σ := rfl

theorem norm_constant (a : K) :
    Algebra.norm k⸨X⸩ (identify f (single 0 a)) =
      single 0 (letI := f.toAlgebra; Algebra.norm k a) := by
  letI := f.toAlgebra
  let e : (K ≃ₐ[k] K) ≃ (Extension f ≃ₐ[k⸨X⸩] Extension f) := autEquiv f
  apply (algebraMap k⸨X⸩ (Extension f)).injective
  rw [Algebra.norm_eq_prod_automorphisms, algebraMap_single,
    ← Equiv.prod_comp e (fun σ => σ (identify f (single 0 a)))]
  change _ = identify f (C (algebraMap k K (Algebra.norm k a)))
  rw [Algebra.norm_eq_prod_automorphisms, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  change liftAut f σ (identify f (single 0 a)) = _
  rw [liftAut_apply, map_single, C_apply]
  rfl

theorem norm_single (j : ℤ) (a : K) :
    Algebra.norm k⸨X⸩ (identify f (single j a)) =
      single (constDegree f • j) (letI := f.toAlgebra; Algebra.norm k a) := by
  have he : single j a = single 0 a * single j (1 : K) := by simp
  rw [he, map_mul, map_mul, norm_constant,
    ← show algebraMap k⸨X⸩ (Extension f) (single j 1) = identify f (single j 1) by
      rw [algebraMap_single, map_one],
    Algebra.norm_algebraMap, degree, single_pow, one_pow,
    single_mul_single, zero_add, mul_one]

theorem trace_coeff (x : K⸨X⸩) (j : ℤ) :
    (Algebra.trace k⸨X⸩ (Extension f) (identify f x)).coeff j =
      (letI := f.toAlgebra; Algebra.trace k K (x.coeff j)) := by
  letI := f.toAlgebra
  let e : (K ≃ₐ[k] K) ≃ (Extension f ≃ₐ[k⸨X⸩] Extension f) := autEquiv f
  have h := trace_eq_sum_automorphisms (K := k⸨X⸩) (identify f x)
  rw [← Equiv.sum_comp e (fun σ => σ (identify f x)), algebraMap_apply] at h
  have h' := congrArg (fun y => ((identify f).symm y).coeff j) h
  simp only [RingEquiv.symm_apply_apply, map_sum, coeff_sum, WittLift.map_coeff,
    e] at h'
  apply f.injective
  rw [h']
  change _ = algebraMap k K (Algebra.trace k K (x.coeff j))
  rw [trace_eq_sum_automorphisms]
  rfl

end Extension
end
end GL3LLC.LaurentConstants
