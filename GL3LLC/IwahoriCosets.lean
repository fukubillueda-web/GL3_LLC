import GL3LLC.IwahoriDigits

/-!
# Representatives for consecutive positive Iwahori subgroups

Multiplying a difference on the left by an integral unit preserves its
layer. This identifies the cosets in the even automorphic calculation
with the additive digits of the corresponding matrices.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.IwahoriCosets

open IwahoriUnits IwahoriDigits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (r : ℤ) (hr : 0 < r)

/-- The congruence test only requires the base point to lie in the subgroup. -/
theorem inv_mul_mem_iff {g : Matrix.GeneralLinearGroup (Fin 3) F} (hg : g ∈ U F r hr)
    (h : Matrix.GeneralLinearGroup (Fin 3) F) :
    g⁻¹ * h ∈ U F (r + 1) (by omega) ↔ InIwahoriPower F (r + 1) (h.val - g.val) := by
  rw [mem_U, Units.val_mul]
  constructor
  · intro hu
    have h0 := order_of_sub_one F hr ((mem_U F r hr g).mp hg)
    simpa only [zero_add, mul_sub, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
      IwahoriTraceDual.mul_mem F h0 hu
  · intro hd
    have h0 := order_of_sub_one F hr ((mem_U F r hr g⁻¹).mp ((U F r hr).inv_mem hg))
    simpa only [zero_add, mul_sub, Units.inv_mul] using IwahoriTraceDual.mul_mem F h0 hd

variable (A : Matrix (Fin 3) (Fin 3) F) (hA : InIwahoriPower F r A)

/-- The representative obtained by translating a scaled diagonal digit by one. -/
noncomputable def rep (x : Fin 3 → ResidueField F) : Matrix.GeneralLinearGroup (Fin 3) F :=
  oneAdd F r hr (A * diag F x) (scaled_digit_mem F hA x)

@[simp] theorem rep_val (x : Fin 3 → ResidueField F) :
    (rep F r hr A hA x).val = 1 + A * diag F x := rfl

@[simp] theorem rep_mem (x : Fin 3 → ResidueField F) :
    rep F r hr A hA x ∈ U F r hr :=
  oneAdd_mem F r hr _ _

variable {B : Matrix (Fin 3) (Fin 3) F} (hB : InIwahoriPower F (-r) B)
  (hAB : A * B = 1) (hBA : B * A = 1)

include hB hAB hBA in
theorem exists_unique_rep (g : Matrix.GeneralLinearGroup (Fin 3) F) (hg : g ∈ U F r hr) :
    ∃! x, (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega) := by
  have he (x : Fin 3 → ResidueField F) :
      (rep F r hr A hA x)⁻¹ * g ∈ U F (r + 1) (by omega) ↔
        InIwahoriPower F (r + 1) (g.val - 1 - A * diag F x) := by
    rw [inv_mul_mem_iff F r hr (rep_mem F r hr A hA x) g, rep_val, sub_add_eq_sub_sub]
  exact (existsUnique_congr he).mpr
    (exists_unique_scaled_digit F hA hB hAB hBA (g.val - 1) hg)

include hB hAB hBA in
theorem rep_inv_mul_rep_mem_iff (x y : Fin 3 → ResidueField F) :
    (rep F r hr A hA x)⁻¹ * rep F r hr A hA y ∈ U F (r + 1) (by omega) ↔ x = y := by
  have hu := exists_unique_rep F r hr A hA hB hAB hBA _ (rep_mem F r hr A hA y)
  constructor
  · intro hx
    exact hu.unique hx (by simp)
  · rintro rfl
    simp

end GL3LLC.IwahoriCosets
