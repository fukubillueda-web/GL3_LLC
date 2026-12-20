import GL3LLC.LocalSkewInduce

/-!
# Restoring the action of central residue units

Extend the character on the principal subgroup using Teichmüller units.
Trivial intersection gives uniqueness and permits the vanishing and
multiplicativity assertions to be carried across the center.
-/

namespace GL3LLC.LocalUnram.Skew.Central

noncomputable section
open scoped Classical

variable {H C : Type} [Group H] [Group C] (Z : C →* H)
  (comm : ∀ c h, Z c * h = h * Z c) (U V : Subgroup H)

def product : Subgroup H where
  carrier := {x | ∃ c, ∃ u ∈ U, Z c * u = x}
  one_mem' := ⟨1,1,U.one_mem,by rw [map_one,one_mul]⟩
  mul_mem' := by
    rintro a b ⟨c,u,hu,rfl⟩ ⟨d,v,hv,rfl⟩
    exact ⟨c*d,u*v,U.mul_mem hu hv,by
      rw [map_mul,mul_assoc,← mul_assoc (Z d),comm d u,mul_assoc,mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨c,u,hu,rfl⟩
    exact ⟨c⁻¹,u⁻¹,U.inv_mem hu,by rw [mul_inv_rev,map_inv,← map_inv,comm]⟩

theorem mem (h : H) : h ∈ product Z comm U ↔ ∃ c, ∃ u ∈ U, Z c * u = h := Iff.rfl

theorem mono (hv : V ≤ U) : product Z comm V ≤ product Z comm U := by
  rintro h ⟨c,u,hu,rfl⟩
  exact ⟨c,u,hv hu,rfl⟩

theorem left (c : C) : Z c ∈ product Z comm U := ⟨c,1,U.one_mem,mul_one _⟩

theorem right {u : H} (hu : u ∈ U) : u ∈ product Z comm U :=
  ⟨1,u,hu,by rw [map_one,one_mul]⟩

variable (sep : ∀ c, Z c ∈ U → c = 1) (nested : V ≤ U)

include sep in
theorem unique {u v : H} (hu : u ∈ U) (hv : v ∈ U) {c d : C}
    (h : Z c * u = Z d * v) : c = d ∧ u = v := by
  have he : Z (d⁻¹*c) = v * u⁻¹ := by
    rw [map_mul,map_inv, eq_mul_inv_iff_mul_eq, mul_assoc,h,inv_mul_cancel_left]
  have hcd : d⁻¹ * c = 1 := sep _ (he.symm ▸ U.mul_mem hv (U.inv_mem hu))
  have hd := (inv_mul_eq_one.mp hcd).symm
  rw [hd] at h
  exact ⟨hd,mul_left_cancel h⟩

include sep nested in
theorem test {u : H} (hu : u ∈ U) : u ∈ product Z comm V ↔ u ∈ V := by
  constructor
  · rintro ⟨d,v,hv,he⟩
    have hh : Z d * v = Z 1 * u := he.trans (by rw [map_one,one_mul])
    exact (unique Z U sep (nested hv) hu hh).2 ▸ hv
  · exact right Z comm V

variable (κ : C →* ℂ) (η : H → ℂ)

def extend (h : H) : ℂ :=
  if hs : ∃ c, ∃ v ∈ V, Z c * v = h then
    κ hs.choose * η hs.choose_spec.choose
  else 0

include sep nested in
theorem extend_eq (c : C) (v : H) (hv : v ∈ V) :
    extend Z V κ η (Z c * v) = κ c * η v := by
  have h : ∃ d, ∃ w ∈ V, Z d * w = Z c * v := ⟨c,v,hv,rfl⟩
  obtain ⟨he,hv'⟩ := unique Z U sep (nested h.choose_spec.choose_spec.1)
    (nested hv) h.choose_spec.choose_spec.2
  rw [extend,dif_pos h]
  exact congrArg₂ (· * ·) (congrArg κ he) (congrArg η hv')

include sep nested in
theorem principal {v : H} (hv : v ∈ V) :
    extend Z V κ η v = η v := by
  simpa using extend_eq Z U V sep nested κ η 1 v hv

include sep nested in
theorem multiplicative (hm : ∀ x ∈ V, ∀ y ∈ V, η (x*y) = η x * η y) :
    ∀ a ∈ product Z comm V, ∀ b ∈ product Z comm V,
      extend Z V κ η (a*b) = extend Z V κ η a * extend Z V κ η b := by
  rintro _ ⟨c,u,hu,rfl⟩ _ ⟨d,v,hv,rfl⟩
  have he : Z c * u * (Z d * v) = Z (c*d) * (u*v) := by
    rw [map_mul,mul_assoc,← mul_assoc u,← comm d u,mul_assoc,mul_assoc]
  rw [he,extend_eq Z U V sep nested _ _ _ _ (V.mul_mem hu hv),
    extend_eq Z U V sep nested _ _ _ _ hu,extend_eq Z U V sep nested _ _ _ _ hv,
    hm _ hu _ hv,map_mul]
  ring

include sep nested in
theorem restriction (χ : H → ℂ)
    (hZ : ∀ c h, χ (Z c * h) = κ c * χ h)
    (hr : ∀ u ∈ U, χ u = if u ∈ V then χ 1 * η u else 0) :
    ∀ h ∈ product Z comm U,
      χ h = if h ∈ product Z comm V then χ 1 * extend Z V κ η h else 0 := by
  rintro _ ⟨c,u,hu,rfl⟩
  rw [hZ,hr _ hu,(product Z comm V).mul_mem_cancel_left (left Z comm V c),
    test Z comm U V sep nested hu]
  split
  · rename_i hv
    rw [extend_eq Z U V sep nested _ _ _ _ hv]
    ring
  · rw [mul_zero]

end
end GL3LLC.LocalUnram.Skew.Central

