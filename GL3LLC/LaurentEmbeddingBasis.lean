import GL3LLC.LaurentEmbeddingTaylor

/-!
# Laurent series as a finite free extension under substitution

For a parameter T of positive order e, expand in the powers of X from
0 to e-1 with coefficients in k((T)). Distinct basis terms have orders
in different residue classes modulo e. Finite approximations to the
expansion therefore stabilize coefficient by coefficient.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

noncomputable section

variable {k : Type*} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

/-- The expansion map for the candidate basis 1, X, ..., X^(e-1). -/
def expansion : (Fin T.order.toNat → k⸨X⸩) →+ k⸨X⸩ where
  toFun f := ∑ i, embed T hT (f i) * single (i.val : ℤ) 1
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem expansion_apply (f : Fin T.order.toNat → k⸨X⸩) :
    expansion T hT f = ∑ i, embed T hT (f i) * single (i.val : ℤ) 1 := rfl

theorem expansion_single (i : Fin T.order.toNat) (x : k⸨X⸩) :
    expansion T hT (Pi.single i x) = embed T hT x * single (i.val : ℤ) 1 := by
  rw [expansion_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · simp

theorem term_order (i : Fin T.order.toNat) (x : k⸨X⸩) (hx : x ≠ 0) :
    (embed T hT x * single (i.val : ℤ) 1).order = T.order * x.order + i.val := by
  have h : embed T hT x ≠ 0 := (map_ne_zero_iff _ (embed T hT).injective).mpr hx
  rw [order_mul h (single_ne_zero one_ne_zero), embed_order, order_single one_ne_zero]

private theorem distinct_weights {i j : Fin T.order.toNat} (hij : i ≠ j) (x y : ℤ) :
    T.order * x + i.val ≠ T.order * y + j.val := by
  intro h
  have hem := congrArg (fun m => m % T.order) h
  simp only [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg i.val)
    (show (i.val : ℤ) < T.order by omega),
    Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (show (j.val : ℤ) < T.order by omega)] at hem
  exact hij (Fin.ext (by omega))

theorem expansion_orderTop_iff (f : Fin T.order.toNat → k⸨X⸩) (r : ℤ) :
    (r : WithTop ℤ) ≤ (∑ i, embed T hT (f i) * single (i.val : ℤ) 1).orderTop ↔
      ∀ i, f i ≠ 0 → r ≤ T.order * (f i).order + i.val := by
  classical
  constructor
  · intro h j hj
    let s := Finset.univ.filter (fun i => f i ≠ 0)
    let w := fun i => T.order * (f i).order + i.val
    have hs (i) : i ∈ s ↔ f i ≠ 0 := by simp [s]
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s w ⟨j, (hs j).mpr hj⟩
    have hfi := (hs i).mp hi
    apply le_trans _ (hmin j ((hs j).mpr hj))
    by_contra! hl
    have hc := coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le h)
    rw [coeff_sum, Finset.sum_eq_single i] at hc
    · have ho : (embed T hT (f i) * single (i.val : ℤ) 1).order = w i :=
        term_order T hT i _ hfi
      rw [← ho, coeff_order_eq_zero] at hc
      exact (mul_ne_zero ((map_ne_zero_iff _ (embed T hT).injective).mpr hfi)
        (single_ne_zero one_ne_zero)) hc
    · intro l _ hl
      by_cases hfl : f l = 0
      · simp [hfl]
      apply coeff_eq_zero_of_lt_order
      rw [term_order T hT l _ hfl]
      exact lt_of_le_of_ne (hmin l ((hs l).mpr hfl)) (distinct_weights T hl.symm _ _)
    · simp
  intro h
  apply AtLeast.sum
  intro i _
  by_cases hi : f i = 0
  · simp [hi, AtLeast]
  exact (AtLeast.of_order _).weaken (by rw [term_order T hT i _ hi]; exact h i hi)

theorem expansion_coeff_iff (f : Fin T.order.toNat → k⸨X⸩) (r : ℤ) :
    AtLeast r (expansion T hT f) ↔
      ∀ i j, T.order * j + i.val < r → (f i).coeff j = 0 := by
  rw [AtLeast, expansion_apply, expansion_orderTop_iff]
  constructor
  · intro h i j hj
    by_cases hi : f i = 0
    · simp [hi]
    apply coeff_eq_zero_of_lt_order
    exact (mul_lt_mul_iff_right₀ hT).mp (by have := h i hi; omega)
  intro h i hi
  by_contra! hl
  exact hi (coeff_order_eq_zero.mp (h i _ hl))

theorem expansion_injective : Function.Injective (expansion T hT) := by
  intro f g he
  have h : expansion T hT (f-g) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  funext i
  ext j
  rw [Pi.zero_apply, coeff_zero]
  apply (expansion_coeff_iff T hT (f-g) (T.order*j + i.val + 1)).mp _ i j (by omega)
  rw [h]
  exact AtLeast.zero _

private theorem realizes (r : ℤ) (b : k) :
    ∃ f, AtLeast r (expansion T hT f) ∧ (expansion T hT f).coeff r = b := by
  let q := r / T.order
  let i : Fin T.order.toNat := ⟨(r % T.order).toNat, by
    have := Int.emod_lt_of_pos r hT
    omega⟩
  have hi : (i.val : ℤ) = r % T.order := Int.toNat_of_nonneg (Int.emod_nonneg _ hT.ne')
  have hm : T.order * q + i.val = r := by
    rw [hi, add_comm]
    exact Int.emod_add_mul_ediv _ _
  let c := b / T.leadingCoeff ^ q
  refine ⟨Pi.single i (single q c), ?_, ?_⟩
  · rw [expansion_single]
    exact (((show AtLeast q (single q c) from orderTop_single_le).substitute T hT).mul
      (show AtLeast (i.val : ℤ) (single (i.val : ℤ) (1 : k)) from orderTop_single_le)).weaken hm.ge
  rw [expansion_single, embed_single, C_apply, coeff_mul_single, mul_one,
    coeff_single_mul, sub_zero, show r - i.val = T.order * q from by omega,
    ← order_zpow _ (parameter_ne_zero T hT), ← leadingCoeff_eq,
    leadingCoeff_zpow]
  exact div_mul_cancel₀ _ (zpow_ne_zero _ (leadingCoeff_eq_zero.not.mpr (parameter_ne_zero T hT)))

/-- Every finite precision can be achieved by a finite expansion. -/
theorem approximation (x : k⸨X⸩) (r : ℤ) :
    ∃ f, AtLeast r (x - expansion T hT f) := by
  suffices h : ∀ n : ℕ, ∃ f, AtLeast (x.order + n) (x - expansion T hT f) by
    obtain ⟨f, hf⟩ := h (r - x.order).toNat
    exact ⟨f, hf.weaken (by omega)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [Nat.cast_zero, add_zero, map_zero, sub_zero] using AtLeast.of_order x
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg, hc⟩ := realizes T hT (x.order+n) ((x - expansion T hT f).coeff (x.order+n))
    refine ⟨f+g, ?_⟩
    rw [map_add, ← sub_sub]
    apply AtLeast.of_coeff
    intro j hj
    by_cases he : j = x.order + n
    · rw [he, coeff_sub, hc, sub_self]
    exact (hf.sub hg).coeff _ (by omega)

/-- Two approximants must agree in each coefficient visible at their
common precision. -/
theorem approximation_congr (x : k⸨X⸩) (r s : ℤ) {f g : Fin T.order.toNat → k⸨X⸩}
    (hf : AtLeast r (x - expansion T hT f)) (hg : AtLeast s (x - expansion T hT g))
    (i : Fin T.order.toNat) (j : ℤ)
    (hr : T.order*j + i.val < r) (hs : T.order*j + i.val < s) :
    (f i).coeff j = (g i).coeff j := by
  have h := (hg.weaken (min_le_right r s)).sub (hf.weaken (min_le_left r s))
  rw [sub_sub_sub_cancel_left, ← map_sub] at h
  have hz := (expansion_coeff_iff T hT _ _).mp h i j (lt_min hr hs)
  rwa [Pi.sub_apply, coeff_sub, sub_eq_zero] at hz

/-- Take the stable coefficients of the approximants. The lower bound
on their support is uniform, even if the original series has poles. -/
private theorem stable (x : k⸨X⸩) (f : ℤ → Fin T.order.toNat → k⸨X⸩)
    (hf : ∀ r, AtLeast r (x - expansion T hT (f r))) :
    ∃ g, ∀ r : ℤ, AtLeast r (expansion T hT (g - f r)) := by
  let c := fun (i : Fin T.order.toNat) (j : ℤ) => (f (T.order*j + i.val + 1) i).coeff j
  have hb (i : Fin T.order.toNat) : BddBelow (Function.support (c i)) := by
    refine ⟨x.order / T.order, ?_⟩
    intro j hj
    by_contra! h
    have hi : (i.val : ℤ) < T.order := by omega
    have hm := mul_le_mul_of_nonneg_left
      (show j + 1 ≤ x.order / T.order by omega) hT.le
    rw [mul_add, mul_one] at hm
    have he := Int.ediv_mul_le x.order hT.ne'
    rw [mul_comm] at he
    have hw : T.order*j + i.val < x.order := by omega
    have h₀ : AtLeast x.order (x - expansion T hT 0) := by
      rw [map_zero, sub_zero]
      exact AtLeast.of_order _
    have e := approximation_congr T hT x _ _ (hf (T.order*j + i.val + 1)) h₀ i j
      (by omega) hw
    rw [Pi.zero_apply, coeff_zero] at e
    exact hj e
  let g := fun i => (HahnSeries.mk (c i) (Set.IsWF.isPWO (hb i).wellFoundedOn_lt) : k⸨X⸩)
  refine ⟨g, ?_⟩
  intro r
  rw [expansion_coeff_iff]
  intro i j hj
  rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
  exact approximation_congr T hT x _ _ (hf (T.order*j + i.val + 1)) (hf r) i j (by omega) hj

/-- The substitution extension has the power basis 1, X, ..., X^(e-1).
This holds without a separability assumption. -/
theorem existsUnique_expansion (x : k⸨X⸩) :
    ∃! f : Fin T.order.toNat → k⸨X⸩,
      x = ∑ i, embed T hT (f i) * single (i.val : ℤ) 1 := by
  choose f hf using approximation T hT x
  obtain ⟨g, hg⟩ := stable T hT x f hf
  have he : x = expansion T hT g := by
    ext j
    have h := (hf (j+1)).sub (hg (j+1))
    rw [map_sub, sub_sub_sub_cancel_right] at h
    have hc := h.coeff j (by omega)
    rwa [coeff_sub, sub_eq_zero] at hc
  exact ⟨g, he, fun _ h => expansion_injective T hT (h.symm.trans he)⟩

theorem expansion_bijective : Function.Bijective (expansion T hT) := by
  refine ⟨expansion_injective T hT, fun x => ?_⟩
  obtain ⟨f, hf, _⟩ := existsUnique_expansion T hT x
  exact ⟨f, hf.symm⟩

/-- Coordinates of an arbitrary series over the parameter field. -/
def coords : k⸨X⸩ ≃+ (Fin T.order.toNat → k⸨X⸩) :=
  (AddEquiv.ofBijective (expansion T hT) (expansion_bijective T hT)).symm

@[simp] theorem expansion_coords (x : k⸨X⸩) : expansion T hT (coords T hT x) = x :=
  (coords T hT).symm_apply_apply x

@[simp] theorem coords_expansion (f : Fin T.order.toNat → k⸨X⸩) :
    coords T hT (expansion T hT f) = f := (coords T hT).apply_symm_apply f

theorem coords_orderTop_iff (x : k⸨X⸩) (r : ℤ) :
    (r : WithTop ℤ) ≤ x.orderTop ↔
      ∀ i, (↑((r + T.order - 1 - (i.val : ℤ)) / T.order) : WithTop ℤ) ≤
        (coords T hT x i).orderTop := by
  conv_lhs => rw [← expansion_coords T hT x, expansion_apply, expansion_orderTop_iff]
  apply forall_congr'
  intro i
  by_cases hi : coords T hT x i = 0
  · simp [hi]
  rw [← order_eq_orderTop_of_ne_zero hi, WithTop.coe_le_coe, Int.ediv_le_iff_le_mul hT,
    mul_comm _ T.order]
  constructor
  · intro h
    have := h hi
    omega
  intro h _
  omega

theorem coords_orderTop (x : k⸨X⸩) (i : Fin T.order.toNat) :
    (↑((x.order + T.order - 1 - (i.val : ℤ)) / T.order) : WithTop ℤ) ≤
      (coords T hT x i).orderTop :=
  (coords_orderTop_iff T hT x _).mp (AtLeast.of_order x) i

variable {L : Type*} [Field L] [Algebra k⸨X⸩ L] (u : k⸨X⸩ ≃+* L)
  (hu : ∀ x, algebraMap k⸨X⸩ L x = u (embed T hT x))

/-- Expansion as a linear equivalence, for an algebra with the given
substitution as its structure map. -/
def expansionEquiv : (Fin T.order.toNat → k⸨X⸩) ≃ₗ[k⸨X⸩] L where
  toFun f := u (expansion T hT f)
  invFun y := coords T hT (u.symm y)
  left_inv f := by simp
  right_inv y := by simp
  map_add' f g := by simp
  map_smul' c f := by
    simp only [expansion_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply]
    rw [Algebra.smul_def, hu]

/-- The basis of the extension consisting of powers of the original
parameter of the target. -/
def basis : Module.Basis (Fin T.order.toNat) k⸨X⸩ L :=
  Module.Basis.ofEquivFun (expansionEquiv T hT u hu).symm

theorem basis_apply (i : Fin T.order.toNat) :
    basis T hT u hu i = u (single (i.val : ℤ) 1) := by
  rw [basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change u (expansion T hT (Pi.single i 1)) = _
  rw [expansion_single, map_one, one_mul]

theorem basis_repr (x : k⸨X⸩) (i : Fin T.order.toNat) :
    (basis T hT u hu).repr (u x) i = coords T hT x i := by
  rw [basis, Module.Basis.ofEquivFun_repr_apply]
  change coords T hT (u.symm (u x)) i = _
  rw [RingEquiv.symm_apply_apply]

include hu in
theorem finite : Module.Finite k⸨X⸩ L := Module.Finite.of_basis (basis T hT u hu)

include hu in
theorem finrank : Module.finrank k⸨X⸩ L = T.order.toNat := by
  rw [Module.finrank_eq_card_basis (basis T hT u hu), Fintype.card_fin]

end
end GL3LLC.LaurentEmbedding
