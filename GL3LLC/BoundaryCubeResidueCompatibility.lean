import GL3LLC.BoundaryCharacterExtension
import Mathlib.Tactic

open LanglandsFirstMainLemma
open GL3LLC

noncomputable section

namespace GL3LLC.BoundaryCubeResidueCompatibility

/-!  The quartic calculation needed by the boundary character extension.

The manuscript's root calculation gives the Artin--Schreier difference
`r₀ - r₁ = (r₁⁻¹)^3 - r₁⁻¹`.  The only property of the residue character
used here is Frobenius invariance.  Thus this lemma is independent of the
local-field and representation-theoretic construction. -/
theorem quartic_root_residue_phase
    {k : Type*} [Field k] [CharP k 3]
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D y : k} (_hC : C ≠ 0) (hD : D ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0) :
    Psi (-(C ^ 2 / D)) = Psi (-(y ^ 2 / D)) := by
  have hrel : C ^ 2 / D - y ^ 2 / D =
      (y ^ 2 / D)⁻¹ ^ 3 - (y ^ 2 / D)⁻¹ := by
    have hy0 : y ≠ 0 := by
      intro hy0
      subst y
      exact hD (by simpa using hy)
    have hD0 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    field_simp [hD, hy0]
    have hc : C * y ^ 3 = y ^ 4 + D ^ 2 := by
      linear_combination -hy
    calc
      y ^ 6 * (C ^ 2 - y ^ 2) = (C * y ^ 3) ^ 2 - y ^ 8 := by ring
      _ = (y ^ 4 + D ^ 2) ^ 2 - y ^ 8 := by rw [hc]
      _ = D ^ 2 * (D ^ 2 - y ^ 4) := by
        have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
        ring_nf
        linear_combination (y ^ 4 * D ^ 2) * h3
  have hneg (z : k) : Psi (-z) = (Psi z)⁻¹ := by
    have h := AddChar.map_add_eq_mul Psi z (-z)
    rw [add_neg_cancel, AddChar.map_zero_eq_one] at h
    calc
      Psi (-z) = 1 * Psi (-z) := by simp
      _ = (Psi z)⁻¹ * Psi z * Psi (-z) := by simp
      _ = (Psi z)⁻¹ * (Psi z * Psi (-z)) := by ac_rfl
      _ = (Psi z)⁻¹ * 1 := by rw [← h]
      _ = (Psi z)⁻¹ := by simp
  have hsub (a b : k) : Psi (a - b) = Psi a * (Psi b)⁻¹ := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hneg]
  have hdiff : Psi (C ^ 2 / D - y ^ 2 / D) = 1 := by
    rw [hrel]
    calc
      Psi ((y ^ 2 / D)⁻¹ ^ 3 - (y ^ 2 / D)⁻¹) =
          Psi ((y ^ 2 / D)⁻¹ ^ 3) *
            (Psi ((y ^ 2 / D)⁻¹))⁻¹ := hsub _ _
      _ = Psi ((y ^ 2 / D)⁻¹) *
            (Psi ((y ^ 2 / D)⁻¹))⁻¹ := by rw [hFrob]
      _ = 1 := by simp
  have hphase : Psi (C ^ 2 / D) = Psi (y ^ 2 / D) := by
    have hquot : Psi (C ^ 2 / D) / Psi (y ^ 2 / D) = 1 := by
      change Psi (C ^ 2 / D) * (Psi (y ^ 2 / D))⁻¹ = 1
      calc
        Psi (C ^ 2 / D) * (Psi (y ^ 2 / D))⁻¹ =
            Psi (C ^ 2 / D - y ^ 2 / D) := (hsub _ _).symm
        _ = 1 := hdiff
    exact div_eq_one.mp hquot
  calc
    Psi (-(C ^ 2 / D)) = (Psi (C ^ 2 / D))⁻¹ := hneg _
    _ = (Psi (y ^ 2 / D))⁻¹ := by rw [hphase]
    _ = Psi (-(y ^ 2 / D)) := (hneg _).symm

/-!  This is the algebraic use of the base restriction.  It derives the
manuscript's intermediate identity

`xi(beta)^3 = omega(A) * Psi(-r₀)`

from the restriction of `xi` to the base field and the already-calculated
value on `beta^3 / A`.  The desired compatibility is not an input here. -/
theorem character_cube_from_base_restriction
    {F L k : Type*} [CommGroup F] [CommGroup L] [Field k]
    (xi : L →* ℂˣ) (ι : F →* L) (omega : F →* ℂˣ)
    (Psi : AddChar k ℂˣ) (beta : L) (A : F) (r₀ : k)
    (hbase : xi.comp ι = omega)
    (hunit : xi (beta ^ 3 / ι A) = Psi (-r₀)) :
    xi beta ^ 3 = omega A * Psi (-r₀) := by
  have hbaseA : xi (ι A) = omega A := by
    have h := congrArg (fun f : F →* ℂˣ => f A) hbase
    simpa using h
  calc
    xi beta ^ 3 = xi (beta ^ 3) := (map_pow xi beta 3).symm
    _ = xi (ι A * (beta ^ 3 / ι A)) := by
      congr 1
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    _ = xi (ι A) * xi (beta ^ 3 / ι A) := map_mul xi _ _
    _ = omega A * Psi (-r₀) := by rw [hbaseA, hunit]

/-!  Final scalar compatibility for the initial trace-zero boundary
parameter.  The two scalar identities supplied by the manuscript are kept
separate: `hunit` is the correction-character principal value, while the
base restriction is used by `character_cube_from_base_restriction`. -/
theorem initial_boundary_cube_compatibility
    {F L k : Type*} [CommGroup F] [CommGroup L] [Field k] [CharP k 3]
    (xi : L →* ℂˣ) (ι : F →* L) (omega : F →* ℂˣ)
    (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0)
    (beta : L) (A : F) (phiGamma : ℂˣ)
    (hbase : xi.comp ι = omega)
    (hxi_unit : xi (beta ^ 3 / ι A) = Psi (-(C ^ 2 / D)))
    (hphiGamma : phiGamma = Psi (-(y ^ 2 / D))) :
    xi beta ^ 3 = omega A * phiGamma := by
  have hxi_cube := character_cube_from_base_restriction
    xi ι omega Psi beta A (C ^ 2 / D) hbase hxi_unit
  rw [hxi_cube, hphiGamma]
  rw [quartic_root_residue_phase Psi hFrob hC hD hy]

end GL3LLC.BoundaryCubeResidueCompatibility

end
