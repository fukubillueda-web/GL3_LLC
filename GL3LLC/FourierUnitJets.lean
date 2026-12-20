import GL3LLC.LaurentResidueCharacter

/-!
# Polynomial jet representatives for the Laurent unit quotient

Each unit modulo depth m+1 has one representative consisting of a
constant denominator and a polynomial of degree at most m with
constant coefficient one. The last coefficient gives the additive
phase at the corresponding precision, including depth zero.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open HahnSeries CloseFields
noncomputable section

variable {k : Type} [Field k] [Finite k] (m : ℕ) (p : Fin m → k) (a : kˣ)

private def jet : k⸨X⸩ :=
  (1 + ∑ i : Fin m, single ((i.val:ℤ)+1) (p i)) / single 0 (a:k)

omit [Finite k] in
private theorem jet_coeff_nonpos (j : ℤ) (hj : j ≤ 0) :
    (jet m p a).coeff j = (if j = 0 then 1 else 0) / (a:k) := by
  rw [jet, div_eq_mul_inv, inv_single, neg_zero, coeff_mul_single, sub_zero,
    coeff_add, coeff_one, coeff_sum, Finset.sum_eq_zero, add_zero, div_eq_mul_inv]
  · by_cases h : j = 0 <;> simp [h]
  intro i _
  exact coeff_single_of_ne (by omega)

omit [Finite k] in
private theorem jet_nonzero : jet m p a ≠ 0 := by
  intro h
  have he := jet_coeff_nonpos m p a 0 le_rfl
  rw [h, coeff_zero, if_pos rfl] at he
  exact div_ne_zero one_ne_zero a.ne_zero he.symm

private theorem jet_ord : ord k⸨X⸩ (jet m p a) = 0 := by
  have hi : jet m p a ∈ lattice k⸨X⸩ 0 := by
    rw [laurent_mem_lattice_iff]
    intro j hj
    rw [jet_coeff_nonpos m p a j hj.le, if_neg hj.ne, zero_div]
  have hn : jet m p a ∉ lattice k⸨X⸩ 1 := by
    intro h
    have hz := coeff_zero_of_mem_lattice k h (show (0:ℤ) < 1 by omega)
    rw [jet_coeff_nonpos m p a 0 le_rfl, if_pos rfl] at hz
    exact div_ne_zero one_ne_zero a.ne_zero hz
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff _).mpr (jet_nonzero m p a))
  rw [mem_lattice, ← hr, WithTop.coe_le_coe] at hi hn
  rw [← hr, show r = 0 by omega, WithTop.coe_zero]

/-- The unit with normalized numerator coefficients p and constant denominator a. -/
def jetUnit : unitFiltration k⸨X⸩ 0 :=
  ⟨Units.mk0 (jet m p a) (jet_nonzero m p a),
    (mem_unitGroup_iff_ord_eq_zero k⸨X⸩ _).mpr (jet_ord m p a)⟩

theorem jetUnit_val :
    ((jetUnit m p a).val : k⸨X⸩) =
      (1 + ∑ i : Fin m, single ((i.val:ℤ)+1) (p i)) / single 0 (a:k) := rfl

theorem jetUnit_coeff_zero : ((jetUnit m p a).val : k⸨X⸩).coeff 0 = 1 / (a:k) :=
  jet_coeff_nonpos m p a 0 le_rfl

theorem jetUnit_coeff_succ (i : Fin m) :
    ((jetUnit m p a).val : k⸨X⸩).coeff ((i.val:ℤ)+1) = p i / (a:k) := by
  rw [jetUnit_val, div_eq_mul_inv, inv_single, neg_zero, coeff_mul_single, sub_zero,
    coeff_add, coeff_one, if_neg (by omega), zero_add, coeff_sum,
    Finset.sum_eq_single i, coeff_single_same, div_eq_mul_inv]
  · intro j _ hj
    exact coeff_single_of_ne (by omega)
  · simp

theorem jetUnit_coeff :
    ((jetUnit m p a).val : k⸨X⸩).coeff (m:ℤ) =
      if hm : 0 < m then p ⟨m-1, by omega⟩ / (a:k) else 1 / (a:k) := by
  split
  · next hm =>
    have h := jetUnit_coeff_succ m p a ⟨m-1, by omega⟩
    rwa [show (((⟨m-1, by omega⟩ : Fin m).val:ℤ)+1) = (m:ℤ) by simp; omega] at h
  next hm =>
    rw [show (m:ℤ) = 0 by omega, jetUnit_coeff_zero]

private theorem unit_coeff_agree {u v : unitFiltration k⸨X⸩ 0}
    (h : unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le (m+1)) u =
      unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le (m+1)) v)
    (i : ℤ) (hi : i ≤ m) :
    (u.val : k⸨X⸩).coeff i = (v.val : k⸨X⸩).coeff i := by
  rw [← div_eq_one, ← map_div (unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le (m+1))) u v,
    unitFiltrationQuotientMk_eq_one_iff,
    mem_unitFiltration_succ_iff_sub_mem_lattice, Subgroup.coe_div, Units.val_div_eq_div_val] at h
  have hv : ord k⸨X⸩ (v.val : k⸨X⸩) = ↑(0:ℤ) :=
    (mem_unitGroup_iff_ord_eq_zero _ v.val).mp v.property
  rw [show (u.val : k⸨X⸩) / (v.val : k⸨X⸩) - 1 =
      ((u.val : k⸨X⸩) - (v.val : k⸨X⸩)) / (v.val : k⸨X⸩) by rw [sub_div, div_self v.val.ne_zero],
    div_mem_lattice_iff _ _ _ _ _ hv, zero_add] at h
  have he := coeff_zero_of_mem_lattice k h (show i < ((m+1:ℕ):ℤ) by omega)
  rwa [coeff_sub, sub_eq_zero] at he

private theorem jet_injective :
    Function.Injective (fun z : (Fin m → k) × kˣ =>
      unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le (m+1)) (jetUnit m z.1 z.2)) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ h
  have he := unit_coeff_agree m h 0 (by omega)
  rw [jetUnit_coeff_zero, jetUnit_coeff_zero, one_div, one_div, inv_inj] at he
  obtain rfl : a = b := Units.ext he
  have hp : p = q := by
    funext i
    have hi := unit_coeff_agree m h ((i.val:ℤ)+1) (by omega)
    rw [jetUnit_coeff_succ, jetUnit_coeff_succ] at hi
    exact (div_left_inj' a.ne_zero).mp hi
  rw [hp]

variable (k) in
/-- Polynomial jet coordinates for the finite quotient of integral units. -/
def jetEquiv (m : ℕ) :
    ((Fin m → k) × kˣ) ≃ UnitFiltrationQuotient k⸨X⸩ 0 (m+1) (Nat.zero_le _) :=
  Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨jet_injective m, by
      have hc : residueCard k⸨X⸩ = Nat.card k := by
        letI := residueFieldFintype k⸨X⸩
        rw [← Nat.card_congr (laurentResidue k).symm.toEquiv, Nat.card_eq_fintype_card]
        rfl
      rw [Nat.card_prod, Nat.card_fun, Nat.card_units, Nat.card_fin,
        unitFiltrationQuotient_card_zero _ (Nat.succ_pos m), hc, Nat.succ_sub_one, mul_comm]⟩)

variable (k) in
@[simp] theorem jetEquiv_apply (m : ℕ) (p : Fin m → k) (a : kˣ) :
    jetEquiv k m (p,a) =
      unitFiltrationQuotientMk k⸨X⸩ (Nat.zero_le (m+1)) (jetUnit m p a) := rfl

end
end GL3LLC.Fourier
