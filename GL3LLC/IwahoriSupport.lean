import GL3LLC.IwahoriFourier

/-!
# Translating the Fourier support to the general linear group

The additive support around a multiplier of depth `-S` becomes a coset of
the positive unit layer of depth `R = S + 1 - N`. On this coset the
determinant has constant valuation and the cross term of the trace
character is trivial by trace duality.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.GodementJacquet

open Section17IwahoriPowers IwahoriUnits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The additive support condition is equivalent to membership of the
left translate of the unit layer. -/
theorem support_iff (S N R : ℤ) (he : R = S + 1 - N) (hr : 0 < R)
    (b : Group3 F) (hb : InIwahoriPower F (-S) b.val)
    (hi : InIwahoriPower F S (b⁻¹).val) (g : Group3 F) :
    InIwahoriPower F (1 - N) (g.val - b.val) ↔ b⁻¹ * g ∈ U F R hr := by
  rw [mem_U, Units.val_mul]
  constructor
  · intro hg
    have h := IwahoriTraceDual.mul_mem F hi hg
    rwa [mul_sub, Units.inv_mul, show S + (1 - N) = R by omega] at h
  · intro hg
    have h := IwahoriTraceDual.mul_mem F hb hg
    rwa [mul_sub, Units.mul_inv_cancel_left, mul_one, show -S + R = 1 - N by omega] at h

theorem ord_det_unit (r : ℤ) (hr : 0 < r) (y : Group3 F) (hy : y ∈ U F r hr) :
    ord F y.val.det = 0 := by
  rw [mem_U] at hy
  simpa only [add_sub_cancel] using ord_det_one_add_eq_zero F hr hy

theorem ord_det_translate (r : ℤ) (hr : 0 < r) (b y : Group3 F) (hy : y ∈ U F r hr) :
    ord F (b * y).val.det = ord F b.val.det := by
  rw [Units.val_mul, Matrix.det_mul, ord_mul, ord_det_unit F r hr y hy, add_zero]

/-- The term involving both deviations from the identity pairs elements
of the mutually dual layers `1 - N` and `N`. -/
theorem trace_translate (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (S N R : ℤ) (he : R = S + 1 - N) (hr : 0 < R) (hn : 0 < N)
    (b : Group3 F) (hb : InIwahoriPower F (-S) b.val)
    (y u : Group3 F) (hy : y ∈ U F R hr) (hu : u ∈ U F N hn) :
    ψ.character (b * y * u).val.trace =
      ψ.character (b * y).val.trace * ψ.character (b.val * (u.val - 1)).trace := by
  rw [mem_U] at hy hu
  have hby := IwahoriTraceDual.mul_mem F hb hy
  rw [show -S + R = 1 - N by omega] at hby
  have hcross := (IwahoriTraceDual.trace_dual F ψ hψ (1 - N) (u.val - 1)).mpr
    (by rwa [sub_sub_cancel]) _ hby
  have hexp : (b * y * u).val = (b * y).val + b.val * (u.val - 1) +
      b.val * (y.val - 1) * (u.val - 1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, ContinuousAddChar.map_add_eq_mul,
    hcross, mul_one, ContinuousAddChar.map_add_eq_mul]

end GL3LLC.GodementJacquet
