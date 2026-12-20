import GL3LLC.MixedDepressed

/-!
# Scalar translation of a depressed cubic parameter

In the proof of `prop:source-self-twist-bound`, the matrix congruence
transfers the depressed equation to the translated field element.
Isolating the cube of the translation gives the numerical inequality
and the precision needed for translation in the opposite direction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicResidueData Section17IwahoriPowers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (b : ℕ) (hm : m = 4*b) (e : ℤ) (he : ord F (3:F) = (e : WithTop ℤ))
  (hlt : 2 * (b:ℤ) < 3*e) (N s : F) (hA : A.Depressed N s)
  (hs : s ∈ lattice F (-2 * (b:ℤ))) (c : F) (d : ℕ)
  (hc : ord F c = ((-(d:ℤ) : ℤ) : WithTop ℤ)) (hd : 3*d < m)
  (g : Group3 F) (hg : InIwahoriPower F (-2 * (b:ℤ))
    (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)))

local notation "ι" => algebraMap F A.E

private theorem scalar_layer {r : ℤ} {x : F} (hx : x ∈ lattice F r) :
    ι x ∈ lattice A.E (3*r) := by
  rw [mem_lattice, ord_algebraMap, ramification_three F A.E A.degree A.res]
  have h := nsmul_le_nsmul_right ((mem_lattice F).mp hx) 3
  rw [← WithTop.coe_nsmul, nsmul_eq_mul] at h
  simpa only [Nat.cast_ofNat] using h

include hs in
private theorem linear_layer : ι s ∈ lattice A.E (-6 * (b:ℤ)) :=
  lattice_antitone A.E (by omega : -6 * (b:ℤ) ≤ 3 * (-2 * (b:ℤ))) (A.scalar_layer hs)

include hc in
theorem shift_scalar_order : ord A.E (ι c) = ((-3 * (d:ℤ) : ℤ) : WithTop ℤ) := by
  rw [ord_algebraMap, ramification_three F A.E A.degree A.res, hc, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul]
  push_cast
  ring

include hm hA hs hc hd hg in
/-- Transfer the equation satisfied by the conjugate through the matrix congruence. -/
theorem shift_relation :
    (A.β + ι c)^3 + ι s * (A.β + ι c) - ι N ∈ lattice A.E (-2 * (m:ℤ) - 2 * (b:ℤ)) := by
  let X := A.embedAt g A.β
  let Y := A.embed (A.β + ι c)
  let Z := algebraMap F (Mat F) s
  let M := algebraMap F (Mat F) N
  have heq : X^3 + Z * X = M := by
    have h := congrArg (A.embedAt g) (show A.β^3 + ι s * A.β = ι N from hA)
    rw [map_add, map_pow, map_mul, AlgHom.commutes, AlgHom.commutes] at h
    exact h
  have hsub : InIwahoriPower F (-2 * (b:ℤ)) (X - Y) := by
    unfold X Y
    rw [embedAt_apply, map_add, AlgHom.commutes]
    exact hg
  have hY : InIwahoriPower F (-(m:ℤ)) Y := by
    apply (A.layer _ _).mpr
    exact add_mem_lattice A.E ((mem_lattice A.E).mpr A.beta_order.ge)
      (lattice_antitone A.E (by omega : -(m:ℤ) ≤ -3 * (d:ℤ))
        ((mem_lattice A.E).mpr (A.shift_scalar_order c d hc).ge))
  have hX : InIwahoriPower F (-(m:ℤ)) X := by
    simpa only [sub_add_cancel] using IwahoriUnits.add_mem F
      (inIwahoriPower_antitone F (show -(m:ℤ) ≤ -2 * (b:ℤ) by omega) hsub) hY
  have hZ : InIwahoriPower F (-6 * (b:ℤ)) Z := by
    unfold Z
    rw [← A.embed.commutes]
    exact (A.layer _ _).mpr (A.linear_layer b s hs)
  have hpow := StrictMatrixUniformizer.pow_sub_mem F (-(m:ℤ)) (2 * (b:ℤ)) X Y hX hY
    (by rw [show 2 * (b:ℤ) + -(m:ℤ) = -2 * (b:ℤ) by omega]; exact hsub) 3
  have hlin := IwahoriTraceDual.mul_mem F hZ hsub
  have h : InIwahoriPower F (-2 * (m:ℤ) - 2 * (b:ℤ)) (X^3 - Y^3 + Z * (X-Y)) :=
    IwahoriUnits.add_mem F (inIwahoriPower_antitone F (by omega) hpow)
      (inIwahoriPower_antitone F (by omega) hlin)
  rw [← A.layer, map_sub, map_add, map_pow, map_mul, AlgHom.commutes, AlgHom.commutes]
  change InIwahoriPower F _ (Y^3 + Z * Y - M)
  rw [← heq, show Y^3 + Z * Y - (X^3 + Z * X) = -(X^3 - Y^3 + Z * (X-Y)) by
    rw [mul_sub]; abel]
  exact IwahoriUnits.neg_mem F h

include hm he hlt hA hs hd in
/-- After subtracting the pure cube, all terms have the depth of the linear
coefficient times the translation. This estimate works with either sign. -/
private theorem shift_remainder (x : A.E) (hx : x ∈ lattice A.E (-3 * (d:ℤ))) :
    (A.β + x)^3 + ι s * (A.β + x) - ι N - x^3 ∈ lattice A.E (-6 * (b:ℤ) - 3 * (d:ℤ)) := by
  have h3 : (3 : A.E) ∈ lattice A.E (3*e) := by
    simpa only [map_ofNat] using A.scalar_layer ((mem_lattice F).mpr he.ge)
  have hβ : A.β ∈ lattice A.E (-(m:ℤ)) := (mem_lattice A.E).mpr A.beta_order.ge
  have hsum := add_mem_lattice A.E hβ
    (lattice_antitone A.E (by omega : -(m:ℤ) ≤ -3 * (d:ℤ)) hx)
  have hprod := mul_mem_lattice A.E
    (mul_mem_lattice A.E (mul_mem_lattice A.E h3 hβ) hsum) hx
  have hlin := mul_mem_lattice A.E (A.linear_layer b s hs) hx
  rw [show (A.β + x)^3 + ι s * (A.β + x) - ι N - x^3 =
        3 * A.β * (A.β + x) * x + ι s * x by
    rw [← show A.β^3 + ι s * A.β = ι N from hA]
    ring]
  exact add_mem_lattice A.E (lattice_antitone A.E (by omega) hprod)
    (lattice_antitone A.E (by omega) hlin)

include hm he hlt hA hs hc hd hg in
/-- The pure cubic term has to lie in the same lattice as the shifted equation. -/
theorem shift_bound : 2*b ≤ 3*(m-3*d) := by
  have hP := A.shift_relation b hm N s hA hs c d hc hd g hg
  have hR := A.shift_remainder b hm e he hlt N s hA hs d hd (ι c)
    ((mem_lattice A.E).mpr (A.shift_scalar_order c d hc).ge)
  have h := sub_mem_lattice A.E hP (lattice_antitone A.E (by omega) hR)
  rw [sub_sub_cancel, mem_lattice, ord_pow, A.shift_scalar_order c d hc, ← WithTop.coe_nsmul,
    WithTop.coe_le_coe, nsmul_eq_mul] at h
  push_cast at h
  omega

include hm he hlt hA hs hc hd in
/-- Precision of the opposite translation, before using the self-twist bound. -/
theorem negative_shift_error :
    (A.β - ι c)^3 + ι s * (A.β - ι c) - ι N ∈
      lattice A.E (((min (3*(m-3*d)) (2*b+(m-3*d)) : ℕ) : ℤ) - 3 * (m:ℤ)) := by
  have hx := neg_mem_lattice A.E ((mem_lattice A.E).mpr (A.shift_scalar_order c d hc).ge)
  have hR := A.shift_remainder b hm e he hlt N s hA hs d hd (-(ι c)) hx
  have hcube := mul_mem_lattice A.E (mul_mem_lattice A.E hx hx) hx
  rw [← pow_two, ← pow_succ] at hcube
  rw [sub_eq_add_neg A.β]
  simpa only [sub_add_cancel] using add_mem_lattice A.E
    (lattice_antitone A.E (by omega :
      ((min (3*(m-3*d)) (2*b+(m-3*d)) : ℕ) : ℤ) - 3 * (m:ℤ) ≤ -6 * (b:ℤ) - 3 * (d:ℤ)) hR)
    (lattice_antitone A.E (by omega) hcube)

end GL3LLC.CubicParameter
