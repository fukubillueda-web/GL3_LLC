import GL3LLC.AffineLangCover
import GL3LLC.FourierConstantFamily

/-!
# Norms on power series jets

The Laurent norm in a constant extension is the product of the coefficient
Frobenius conjugates. A character of conductor at most n+1 evaluates this
product using only the coefficients through degree n.
-/

open LanglandsFirstMainLemma
open scoped PowerSeries LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.AffineEtale.Lang

open PowerSeries LaurentConstants Fourier WittPolar
noncomputable section

variable (k : Type) [Field k] [Finite k] [CharP k 3]
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

/-- Equality of jets through degree n. -/
def Agree (n : ℕ) (a b : R⟦X⟧) : Prop := ∀ j ≤ n, coeff j a = coeff j b

namespace Agree
variable {a b c d : R⟦X⟧}

@[refl] theorem refl (a : R⟦X⟧) : Agree n a a := fun _ _ => rfl

theorem symm (h : Agree n a b) : Agree n b a := fun j hj => (h j hj).symm

theorem trans (h : Agree n a b) (g : Agree n b c) : Agree n a c :=
  fun j hj => (h j hj).trans (g j hj)

theorem map (h : Agree n a b) (f : R →+* S) :
    Agree n (PowerSeries.map f a) (PowerSeries.map f b) := by
  intro j hj
  rw [coeff_map,coeff_map,h j hj]

theorem mul (h : Agree n a b) (g : Agree n c d) : Agree n (a*c) (b*d) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [h t.1 (by omega),g t.2 (by omega)]

theorem cancel (h : Agree n (a*c) (b*c)) (hc : coeff 0 c = 1) : Agree n a b := by
  have hu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hc]
    exact isUnit_one
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu
  simpa only [mul_assoc,hd,mul_one] using h.mul (refl d)

end Agree

theorem map_map (f : R →+* S) {A : Type} [CommRing A] (g : S →+* A) (a : R⟦X⟧) :
    PowerSeries.map g (PowerSeries.map f a) = PowerSeries.map (g.comp f) a := by
  rw [PowerSeries.map_comp,RingHom.comp_apply]

theorem card_power : ∃ d : ℕ, Nat.card k = 3^d := by
  letI := Fintype.ofFinite k
  obtain ⟨d,_,h⟩ := FiniteField.card k 3
  exact ⟨d,by rw [Nat.card_eq_fintype_card,h]⟩

theorem card_zero : (Nat.card k : k) = 0 := by
  obtain ⟨d,hd⟩ := card_power k
  have hone : 1 < Nat.card k := Finite.one_lt_card
  have hn : d ≠ 0 := fun h => by rw [hd,h,pow_zero] at hone; exact lt_irrefl _ hone
  rw [hd,Nat.cast_pow,CharP.cast_eq_zero k 3,zero_pow hn]

variable (R) [CharP R 3]

/-- The q^i-power map where q is the cardinality of the constant field. -/
def qPow (i : ℕ) : R →+* R := iterateFrobenius R 3 ((card_power k).choose * i)

theorem qPow_apply (i : ℕ) (x : R) : qPow k R i x = x ^ Nat.card k ^ i := by
  rw [qPow,iterateFrobenius_def,pow_mul (3 : ℕ),← (card_power k).choose_spec]

variable {R}

theorem fixed_coeff {A : Type} [Field A] (f : k →+* A) (x : A)
    (hx : x ^ Nat.card k = x) : ∃ y, f y = x := by
  letI := Fintype.ofFinite k
  letI := ZMod.algebra k 3
  have hs := FiniteField.splits_X_pow_card_sub_X (K := k) 3
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at hs
  apply hs.mem_range_of_isRoot
    (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card) (i := f)
  rw [Polynomial.IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,← Nat.card_eq_fintype_card,
    hx,sub_self]

/-- Product of the first d Frobenius conjugates. -/
def period (d : ℕ) (a : R⟦X⟧) : R⟦X⟧ :=
  ∏ i ∈ Finset.range d, PowerSeries.map (qPow k R i) a

theorem map_period [CharP S 3] (f : R →+* S) (d : ℕ) (a : R⟦X⟧) :
    PowerSeries.map f (period k d a) = period k d (PowerSeries.map f a) := by
  rw [period,period,map_prod]
  refine Finset.prod_congr rfl fun i _ => PowerSeries.ext fun j => ?_
  rw [coeff_map,coeff_map,coeff_map,coeff_map,qPow_apply,qPow_apply,map_pow]

theorem iterate_lang (d : ℕ) (a b : R⟦X⟧)
    (h : Agree n (PowerSeries.map (qPow k R 1) b) (a * b)) :
    Agree n (PowerSeries.map (qPow k R d) b) (period k d a * b) := by
  induction d with
  | zero =>
    simp only [period,Finset.range_zero,Finset.prod_empty,one_mul]
    intro j _
    rw [coeff_map,qPow_apply,pow_zero,pow_one]
  | succ d ih =>
    have he : PowerSeries.map (qPow k R d) (PowerSeries.map (qPow k R 1) b) =
        PowerSeries.map (qPow k R (d+1)) b := by
      apply PowerSeries.ext
      intro j
      rw [coeff_map,coeff_map,coeff_map,qPow_apply,qPow_apply,qPow_apply,pow_one,
        pow_succ',pow_mul]
    have hf := h.map (qPow k R d)
    rw [he,map_mul] at hf
    apply hf.trans
    rw [period,Finset.prod_range_succ,mul_comm (∏ _ ∈ _, _),mul_assoc]
    exact (Agree.refl _).mul ih

omit [CharP R 3] in
theorem map_power (f : R →+* S) (a : R⟦X⟧) :
    WittLift.map f (a : R⸨X⸩) = (PowerSeries.map f a : S⸨X⸩) := by
  ext i
  rw [WittLift.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero f
  · exact (coeff_map f _ a).symm

variable {k} {K : Type} [Field K] [Finite K] [CharP K 3]

theorem norm_period (f : k →+* K) (a : K⟦X⟧) :
    WittLift.map f (Algebra.norm k⸨X⸩ (Extension.identify f (a : K⸨X⸩))) =
      (period k (constDegree f) a : K⸨X⸩) := by
  letI := f.toAlgebra
  letI := Fintype.ofFinite k
  let e : (K ≃ₐ[k] K) ≃ (Extension f ≃ₐ[k⸨X⸩] Extension f) := Extension.autEquiv f
  have h := Algebra.norm_eq_prod_automorphisms k⸨X⸩
    (Extension.identify f (a : K⸨X⸩))
  rw [Extension.algebraMap_apply,← Equiv.prod_comp e
      (fun σ => σ (Extension.identify f (a : K⸨X⸩))),
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).prod_comp] at h
  apply (Extension.identify f).injective
  rw [h,period,← Fin.prod_univ_eq_prod_range,map_prod,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change Extension.liftAut f (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ i.val)
    (Extension.identify f (a : K⸨X⸩)) = _
  rw [Extension.liftAut_apply,map_power]
  have he : Extension.coeffAut f (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ i.val) =
      qPow k K i.val := by
    apply RingHom.ext
    intro z
    change (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ i.val) z = _
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      qPow_apply,Nat.card_eq_fintype_card]
  rw [he]

omit [CharP k 3] [Finite k] in
def seriesUnit (a : k⟦X⟧) (ha : coeff 0 a = 1) : k⸨X⸩ˣ :=
  Units.mk0 (a : k⸨X⸩) (by
    have hu : IsUnit a := by
      rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,ha]
      exact isUnit_one
    exact (hu.map (HahnSeries.ofPowerSeries ℤ k)).ne_zero)

omit [CharP k 3] [Finite k] in
@[simp] theorem seriesUnit_val (a : k⟦X⟧) (ha : coeff 0 a = 1) :
    (seriesUnit a ha : k⸨X⸩) = a := rfl

omit [CharP k 3] in
theorem seriesUnit_ord (a : k⟦X⟧) (ha : coeff 0 a = 1) :
    ord k⸨X⸩ (seriesUnit a ha : k⸨X⸩) = ↑(0:ℤ) := by
  rw [ord_laurent (seriesUnit a ha).ne_zero, WithTop.coe_eq_coe,seriesUnit_val]
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (le_of_not_gt ?_)
  · rw [coeff_coe,if_neg (lt_irrefl _),Int.natAbs_zero,ha]
    exact one_ne_zero
  intro h
  apply (seriesUnit a ha).ne_zero
  apply HahnSeries.coeff_order_eq_zero.mp
  rw [seriesUnit_val,coeff_coe,if_pos h]

omit [CharP k 3] in
private theorem eq_of_coeff (ν : ContinuousQuasiChar k⸨X⸩)
    (hn : (canonicalLocalQuasiCharData _ ν).conductor ≤ n + 1)
    (u v : k⸨X⸩ˣ) (hv : ord k⸨X⸩ (v : k⸨X⸩) = ↑(0:ℤ))
    (h : ∀ i : ℤ, i < ↑(n + 1 : ℕ) → (u : k⸨X⸩).coeff i = (v : k⸨X⸩).coeff i) :
    ν u = ν v := by
  have hu : u / v ∈ unitFiltration k⸨X⸩ (n+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,Units.val_div_eq_div_val,
      div_sub_one v.ne_zero,div_mem_lattice_iff _ _ _ _ _ hv,zero_add,laurent_mem_lattice_iff]
    intro i hi
    rw [HahnSeries.coeff_sub,h i (by omega),sub_self]
  rw [← div_eq_one,← map_div]
  exact (canonicalLocalQuasiCharData _ ν).isConductor.trivial _
    (unitFiltration_antitone _ hn hu)

omit [CharP k 3] in
theorem character_agree (ν : ContinuousQuasiChar k⸨X⸩)
    (hn : (canonicalLocalQuasiCharData _ ν).conductor ≤ n + 1)
    {a b : k⟦X⟧} (ha : coeff 0 a = 1) (hb : coeff 0 b = 1) (h : Agree n a b) :
    ν (seriesUnit a ha) = ν (seriesUnit b hb) := by
  apply eq_of_coeff ν hn _ _ (seriesUnit_ord _ hb)
  intro i hi
  rw [seriesUnit_val,seriesUnit_val,coeff_coe,coeff_coe]
  split
  · rfl
  exact h _ (by omega)

theorem norm_value (f : k →+* K) (ν : ContinuousQuasiChar k⸨X⸩)
    (hn : (canonicalLocalQuasiCharData _ ν).conductor ≤ n + 1)
    {a : K⟦X⟧} {b : k⟦X⟧} (ha : coeff 0 a = 1) (hb : coeff 0 b = 1)
    (h : Agree n (period k (constDegree f) a) (PowerSeries.map f b)) :
    baseChange f ν (seriesUnit a ha) = ν (seriesUnit b hb) := by
  rw [baseChange_apply]
  apply eq_of_coeff ν hn _ _ (seriesUnit_ord _ hb)
  intro i hi
  apply f.injective
  rw [coe_normUnits,norm_apply]
  change f ((Algebra.norm k⸨X⸩ (Extension.identify f (a : K⸨X⸩))).coeff i) = _
  rw [seriesUnit_val,← WittLift.map_coeff,← WittLift.map_coeff,norm_period,map_power,
    coeff_coe,coeff_coe]
  split
  · rfl
  exact h _ (by omega)

end
end GL3LLC.AffineEtale.Lang
