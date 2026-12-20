import GL3LLC.StrictCoordinates

/-!
# Normalization of the simple subgroup under a scalar shift

For the congruence in `prop:source-self-twist-bound`, transfer of the
first field layer matches principal units modulo the deep subgroup.
Swapping source and target gives the reverse inclusion.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriUnits CubicIwahoriBasis
open Section17IwahoriPowers

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (b : ℕ) (hm : m = 4*b) (c : F)
  (hc : algebraMap F A.E c ∈ lattice A.E (1-(m:ℤ)))
  (g : Group3 F) (hg : g ∈ U F 1 (by decide))
  (hclose : InIwahoriPower F (-2 * (b:ℤ))
    (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)))

include hg in
theorem unit_conj_layers (r : ℤ) (X : Mat F) :
    InIwahoriPower F r X ↔ InIwahoriPower F r (g.val * X * (g⁻¹).val) :=
  conj_layers g (order_of_sub_one F (by decide : (0:ℤ) < 1) hg)
    (order_of_sub_one F (by decide : (0:ℤ) < 1) ((U F 1 (by decide)).inv_mem hg)) r X

include hg in
theorem unit_conj_U (r : ℤ) (hr : 0 < r) (x : Group3 F) :
    x ∈ U F r hr ↔ g⁻¹*x*g ∈ U F r hr := by
  simpa only [inv_inv] using
    conj_U g⁻¹ (unit_conj_layers g⁻¹ ((U F 1 (by decide)).inv_mem hg)) r hr x

include hg in
theorem unit_layer (r : ℤ) (x : A.E) :
    InIwahoriPower F r (A.embedAt g x) ↔ x ∈ lattice A.E r := by
  rw [embedAt_apply, ← unit_conj_layers g hg, A.layer]

/-- A match with a principal field unit modulo the deep layer suffices. -/
private theorem mem_of_principal_match (x : Group3 F) (t : A.Eˣ)
    (ht : t ∈ unitFiltration A.E 1)
    (hx : InIwahoriPower F ((m/2+1 : ℕ):ℤ) (x.val - A.embed (t:A.E))) : x ∈ A.H := by
  have htU : A.unitEmb t ∈ U F 1 (by decide) :=
    (IwahoriPlaneField.embUnit_mem_U_iff F A.E A.degree A.res A.pi A.uniformizer
      1 (by decide) t).mpr ht
  have htH : A.unitEmb t ∈ A.H :=
    principal_mem_simple F A.E A.degree A.res A.pi A.uniformizer m t ht
  apply (A.H.mul_mem_cancel_left (A.H.inv_mem htH)).mp
  apply deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m
  have h0 := order_of_sub_one F (by decide : (0:ℤ) < 1)
    ((mem_U F _ _ _).mp ((U F 1 (by decide)).inv_mem htU))
  change InIwahoriPower F _ (x.val - (A.unitEmb t).val) at hx
  rw [mem_U, Units.val_mul]
  simpa only [zero_add, mul_sub, Units.inv_mul] using IwahoriTraceDual.mul_mem F h0 hx

include hp hm hg in
private theorem transfer_conj_mem (α δ : A.E)
    (hα : ord A.E α = ((-(m:ℤ) : ℤ) : WithTop ℤ))
    (hδ : ord A.E δ = ((-(m:ℤ) : ℤ) : WithTop ℤ))
    (hsub : InIwahoriPower F (-2 * (b:ℤ)) (A.embedAt g α - A.embed δ))
    (x : Group3 F) (hx : x ∈ A.H) : g*x*g⁻¹ ∈ A.H := by
  obtain ⟨t, u, ht, hu, rfl⟩ :=
    (mem_simple_iff F A.E A.degree A.res A.pi A.uniformizer m x).mp hx
  have hu' := (conj_U g (unit_conj_layers g hg) _ _ u).mp hu
  rw [show g * (A.unitEmb t * u) * g⁻¹ = g * A.unitEmb t * g⁻¹ * (g * u * g⁻¹) by group]
  refine A.H.mul_mem ?_ (deep_le_simple F A.E A.degree A.res A.pi A.uniformizer m hu')
  have ht' : (t:A.E) - 1 ∈ lattice A.E 1 :=
    (mem_unitFiltration_succ_iff_sub_mem_lattice A.E 0 t).mp ht
  obtain ⟨y, hy, he⟩ := StrictLayerTransfer.transfer F A.E A.E A.degree A.res
    (A.embedAt g) A.embed (A.unit_layer g hg) A.layer m hp α δ hα hδ (2 * (b:ℤ))
    (by omega) (by rwa [show 2 * (b:ℤ) - m = -2 * (b:ℤ) by omega]) 1 _ ht'
  let v := principalUnitOf A.E 0 y hy
  have hv : v ∈ unitFiltration A.E 1 := principalUnitOf_mem A.E 0 y hy
  refine A.mem_of_principal_match _ v hv ?_
  have hv' : (v:A.E) - 1 = y := add_sub_cancel_left 1 y
  rw [← hv', map_sub, map_one, map_sub, map_one, sub_sub_sub_cancel_right,
    embedAt_apply, show 2 * (b:ℤ) + 1 = ((m/2+1 : ℕ):ℤ) by omega] at he
  exact he

include hp hm hc hg hclose in
/-- An Iwahori principal unit translating the parameter to the stated
precision normalizes the full simple-character subgroup. -/
theorem shift_normalizes (x : Group3 F) : x ∈ A.H ↔ g⁻¹*x*g ∈ A.H := by
  let δ := A.β + algebraMap F A.E c
  have hβ : ord A.E A.β = ((-(m:ℤ) : ℤ) : WithTop ℤ) := A.order
  have hlt : ord A.E A.β < ord A.E (algebraMap F A.E c) := by
    rw [hβ]
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le ((mem_lattice A.E).mp hc)
  have hδ : ord A.E δ = ((-(m:ℤ) : ℤ) : WithTop ℤ) := by
    unfold δ
    rw [ord_add_eq_min A.E hlt.ne, min_eq_left hlt.le, hβ]
  have hsub : InIwahoriPower F (-2 * (b:ℤ)) (A.embedAt g A.β - A.embed δ) := by
    unfold δ
    rw [embedAt_apply, map_add, AlgHom.commutes]
    exact hclose
  constructor
  · intro hx
    have hi : InIwahoriPower F (-2 * (b:ℤ)) (A.embedAt g⁻¹ δ - A.embed A.β) := by
      apply (unit_conj_layers g hg _ _).mpr
      rw [mul_sub, sub_mul, embedAt_apply, inv_inv, ← mul_assoc, ← mul_assoc,
        Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one, ← embedAt_apply]
      simpa only [neg_sub] using IwahoriUnits.neg_mem F hsub
    simpa only [inv_inv] using A.transfer_conj_mem hp b hm g⁻¹
      ((U F 1 (by decide)).inv_mem hg) δ A.β hδ A.order hi x hx
  · intro hx
    simpa [mul_assoc] using A.transfer_conj_mem hp b hm g hg A.β δ A.order hδ hsub _ hx

end GL3LLC.CubicParameter
