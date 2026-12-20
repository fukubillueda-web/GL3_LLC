import GL3LLC.LaurentResidueCharacter
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quartic phases in Swan degrees one and two

Exact identities for the rational functions also give formal expansions
at zero. On the disk of normalized radius `2m/9` the error after the
quartic part has strictly positive order.
-/

open LanglandsFirstMainLemma
open scoped PowerSeries

namespace GL3LLC.Fourier.Quartic

noncomputable section

section Identities

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The first phase, with `y` denoting the inverse of `1+x`. -/
theorem identity_one (β x y : R) (h : (1+x)*y = 1) :
    -β*y + β*(1+x)^2 =
      (-β*x^4 + β*x^3 + 0*x^2) + x^5*(β*y) := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination -(β*(1+x)^2 + β*x^4 - β*x^3)*h + β*(x+x^2)*y*h3

/-- The second phase with `β = -a+c`. -/
theorem identity_two (a c x y : R) (h : (1+x)*y = 1) :
    a*y^2 + c*y + (-a+c)*(1+x) =
      -c + ((-a+c)*x^4 + (-(a+c))*x^3 + c*x^2) +
        x^5*((-c - (-a+c)*x)*y^2) := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination
    (-((-a+c)*(1+x) + c - ((-a+c)*x^4 + (-(a+c))*x^3 + c*x^2))*((1+x)*y+1) - c*y)*h -
    (-c + (a-2*c)*x - (-a+c)*x^2 - a*x^4 - a*x^5)*y^2*h3

end Identities

section Rational

variable {L : Type*} [Field L] [CharP L 3]

theorem phase_one (β x : L) (hx : 1+x ≠ 0) :
    -β/(1+x) + β*(1+x)^2 =
      (-β*x^4 + β*x^3 + 0*x^2) + x^5*(β/(1+x)) := by
  simpa only [div_eq_mul_inv] using identity_one β x _ (mul_inv_cancel₀ hx)

theorem phase_one_through_five (β x : L) (hx : 1+x ≠ 0) :
    -β/(1+x) + β*(1+x)^2 = β*x^3 - β*x^4 + β*x^5 - β*x^6/(1+x) := by
  rw [phase_one β x hx]
  field_simp
  ring

theorem phase_two (a c x : L) (hx : 1+x ≠ 0) :
    a/(1+x)^2 + c/(1+x) + (-a+c)*(1+x) =
      -c + ((-a+c)*x^4 + (-(a+c))*x^3 + c*x^2) +
        x^5*((-c - (-a+c)*x)/(1+x)^2) := by
  simpa only [div_eq_mul_inv, inv_pow] using identity_two a c x _ (mul_inv_cancel₀ hx)

end Rational

section Bounds

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (M : ℕ) (hM : 0 < M)

include hM

private theorem c_order {c : L} (hc : ↑(-(M : ℤ)) ≤ 2 • ord L c) :
    ↑(-(M : ℤ)) < ord L c := by
  by_cases h : ord L c = ⊤
  · rw [h]; exact WithTop.coe_lt_top _
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hv, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hc
  rw [← hv, WithTop.coe_lt_coe]
  omega

omit hM in
theorem coefficients_one (β : L) (hβ : ord L β = ↑(-(M : ℤ))) :
    ord L (-β) = ↑(-(M : ℤ)) ∧ ord L β = ↑(-(M : ℤ)) ∧
      ↑(-(M : ℤ)) ≤ 2 • ord L 0 := by
  simp [hβ, two_smul]

theorem coefficients_two (a c : L) (ha : ord L a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ 2 • ord L c) :
    ord L (-a+c) = ↑(-(M : ℤ)) ∧ ord L (-(a+c)) = ↑(-(M : ℤ)) ∧
      ↑(-(M : ℤ)) ≤ 2 • ord L c := by
  have ht : ord L a < ord L c := ha.trans_lt (c_order M hM hc)
  have hn : ord L (-a) < ord L c := by rwa [ord_neg]
  rw [ord_add_eq_min L hn.ne, min_eq_left hn.le, ord_neg, ord_neg,
    ord_add_eq_min L ht.ne, min_eq_left ht.le, ha]
  exact ⟨rfl, rfl, hc⟩

variable (x : L) (hx : ↑(2*(M : ℤ)) ≤ 9 • ord L x)

include hx

theorem disk_positive : 0 < ord L x := by
  by_cases h : ord L x = ⊤
  · rw [h]; exact WithTop.coe_lt_top 0
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hv, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hx
  rw [← hv, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  omega

theorem disk_unit : ord L (1+x) = 0 ∧ 1+x ≠ 0 := by
  have ht : ord L 1 < ord L x := by rw [ord_one]; exact disk_positive M hM x hx
  have h := (ord_add_eq_min L ht.ne).trans ((min_eq_left ht.le).trans (ord_one L))
  exact ⟨h, (ord_ne_top_iff L).mp (by rw [h]; simp)⟩

/-- Every term of degree at least five with coefficient order at least
`-M` has strictly positive order throughout the disk. -/
theorem term_bound (j : ℕ) (hj : 5 ≤ j) (b : L) (hb : ↑(-(M : ℤ)) ≤ ord L b) :
    0 < ↑(-(M : ℤ)) + j • ord L x ∧
      ↑(-(M : ℤ)) + j • ord L x ≤ ord L (x^j*b) := by
  constructor
  · apply lt_of_lt_of_le _ (add_le_add_right
      (nsmul_le_nsmul_left (disk_positive M hM x hx).le hj) _)
    by_cases h : ord L x = ⊤
    · rw [h, show 5 = Nat.succ 4 by rfl, succ_nsmul, WithTop.add_top, WithTop.add_top]
      exact WithTop.coe_lt_top 0
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hv, ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at hx
    rw [← hv, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_lt_coe, nsmul_eq_mul]
    omega
  · rw [ord_mul, ord_pow, add_comm]
    exact add_le_add_right hb _

theorem remainder_one (β : L) (hβ : ord L β = ↑(-(M : ℤ))) :
    0 < ↑(-(M : ℤ)) + 5 • ord L x ∧
      ↑(-(M : ℤ)) + 5 • ord L x ≤ ord L (x^5*(β/(1+x))) := by
  apply term_bound M hM x hx 5 le_rfl
  rw [ord_div, (disk_unit M hM x hx).1, sub_zero, hβ]

theorem remainder_two (a c : L) (ha : ord L a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ 2 • ord L c) :
    0 < ↑(-(M : ℤ)) + 5 • ord L x ∧
      ↑(-(M : ℤ)) + 5 • ord L x ≤ ord L (x^5*((-c - (-a+c)*x)/(1+x)^2)) := by
  apply term_bound M hM x hx 5 le_rfl
  rw [ord_div, ord_pow, (disk_unit M hM x hx).1, smul_zero, sub_zero, ← mem_lattice]
  apply sub_mem_lattice
  · rw [mem_lattice, ord_neg]
    exact (c_order M hM hc).le
  rw [mem_lattice, ord_mul, (coefficients_two M hM a c ha hc).1]
  exact le_add_of_nonneg_right (disk_positive M hM x hx).le

theorem disk_phase_one [CharP L 3] (β : L) (hβ : ord L β = ↑(-(M : ℤ))) :
    ∃ r : L, 0 < ord L r ∧
      -β/(1+x) + β*(1+x)^2 = 0 + (-β*x^4 + β*x^3 + 0*x^2) + r := by
  obtain ⟨hp, he⟩ := remainder_one M hM x hx β hβ
  exact ⟨_, hp.trans_le he, by rw [zero_add, phase_one β x (disk_unit M hM x hx).2]⟩

theorem disk_phase_two [CharP L 3] (a c : L) (ha : ord L a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ 2 • ord L c) :
    ∃ r : L, 0 < ord L r ∧
      a/(1+x)^2 + c/(1+x) + (-a+c)*(1+x) =
        -c + ((-a+c)*x^4 + (-(a+c))*x^3 + c*x^2) + r := by
  obtain ⟨hp, he⟩ := remainder_two M hM x hx a c ha hc
  exact ⟨_, hp.trans_le he, phase_two a c x (disk_unit M hM x hx).2⟩

end Bounds

section Formal

open PowerSeries

variable {L : Type*} [Field L]

private theorem geom (L : Type*) [Field L] :
    (1 + X : L⟦X⟧) * (1 + X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

def tailOne (β : L) : L⟦X⟧ :=
  X^5 * (C β * (1+X)⁻¹)

def tailTwo (a c : L) : L⟦X⟧ :=
  X^5 * ((-C c - (-C a + C c)*X) * ((1+X)⁻¹)^2)

private theorem series_char [CharP L 3] : CharP L⟦X⟧ 3 :=
  (RingHom.charP_iff C C_injective 3).mp inferInstance

theorem formal_one [CharP L 3] (β : L) :
    -C β * (1+X)⁻¹ + C β * (1+X)^2 =
      (-C β * X^4 + C β * X^3 + 0*X^2) + tailOne β := by
  letI := series_char (L := L)
  exact identity_one (C β) X _ (geom L)

theorem formal_two [CharP L 3] (a c : L) :
    C a * ((1+X)⁻¹)^2 + C c * (1+X)⁻¹ + (-C a + C c)*(1+X) =
      -C c + ((-C a + C c)*X^4 + (-(C a+C c))*X^3 + C c*X^2) + tailTwo a c := by
  letI := series_char (L := L)
  exact identity_two (C a) (C c) X _ (geom L)

theorem tailOne_five (β : L) : coeff 5 (tailOne β) = β := by
  rw [tailOne, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_C_mul,
    coeff_zero_eq_constantCoeff_apply]
  simp

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem geom_bound (j : ℕ) : coeff j ((1 + X : L⟦X⟧)⁻¹) ∈ lattice L 0 := by
  induction j with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, mem_lattice]
    simp
  | succ j ih =>
    have hh := congrArg (coeff (R := L) (j+1)) (geom L)
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega),
      add_eq_zero_iff_eq_neg] at hh
    rw [hh]
    exact neg_mem ih

private theorem mul_bound {r : ℤ} {f g : L⟦X⟧}
    (hf : ∀ j, coeff j f ∈ lattice L r) (hg : ∀ j, coeff j g ∈ lattice L 0)
    (j : ℕ) : coeff j (f*g) ∈ lattice L r := by
  rw [coeff_mul]
  apply sum_mem_lattice
  intro i _
  simpa only [add_zero] using mul_mem_lattice L (hf i.1) (hg i.2)

private theorem tail_bound {r : ℤ} {f : L⟦X⟧}
    (hf : ∀ j, coeff j f ∈ lattice L r) (j : ℕ) :
    (j < 5 → coeff j (X^5*f) = 0) ∧ (r : WithTop ℤ) ≤ ord L (coeff j (X^5*f)) := by
  rw [coeff_X_pow_mul']
  split
  · exact ⟨fun h => by omega, (mem_lattice L).mp (hf _)⟩
  exact ⟨fun _ => rfl, by simp⟩

variable (M : ℕ)

theorem tailOne_bound (β : L) (hβ : ord L β = ↑(-(M : ℤ))) (j : ℕ) :
    (j < 5 → coeff j (tailOne β) = 0) ∧ ↑(-(M : ℤ)) ≤ ord L (coeff j (tailOne β)) := by
  apply tail_bound
  intro i
  rw [coeff_C_mul]
  simpa only [add_zero] using mul_mem_lattice L ((mem_lattice L).mpr hβ.ge) (geom_bound i)

theorem tailTwo_bound (hM : 0 < M) (a c : L) (ha : ord L a = ↑(-(M : ℤ)))
    (hc : ↑(-(M : ℤ)) ≤ 2 • ord L c) (j : ℕ) :
    (j < 5 → coeff j (tailTwo a c) = 0) ∧ ↑(-(M : ℤ)) ≤ ord L (coeff j (tailTwo a c)) := by
  apply tail_bound
  rw [sq]
  apply mul_bound _ (mul_bound geom_bound geom_bound)
  intro i
  rw [map_sub, map_neg, ← map_neg C, ← map_add C, coeff_C_mul]
  apply sub_mem_lattice
  · apply neg_mem
    rw [coeff_C]
    split
    · exact (mem_lattice L).mpr (c_order M hM hc).le
    exact zero_mem _
  rw [coeff_X]
  split
  · rw [mul_one]
    exact (mem_lattice L).mpr (coefficients_two M hM a c ha hc).1.ge
  rw [mul_zero]
  exact zero_mem _

end Formal

end
end GL3LLC.Fourier.Quartic
