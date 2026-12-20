import GL3LLC.ClassicalTwistConjugacy
import GL3LLC.AutomorphicShiftNormalize
import GL3LLC.AutomorphicTranslationError

/-!
# Evaluating the character on a translated field unit

The trace on a matrix error is killed beyond depth m, whereas the
field part is killed already beyond depth m/2 by the different.
This distinction permits removing the denominator of the translated
unit even at the boundary. We then compute both contributions together
by the trace of the rank-one formula for translation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic IwahoriUnits Section17IwahoriPowers
open IwahoriDeterminantPhase CubicIwahoriBasis StationaryQuadraticConductor

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (hp : ¬ 3 ∣ m) (b : ℕ) (hm : m = 4*b)
  (c : F) (ℓ r : ℤ) (hℓ : 0 < ℓ) (hc : algebraMap F A.E c ∈ lattice A.E (ℓ-m))
  (hr : 0 < r)
  (g : Group3 F) (hg : g ∈ U F 1 (by decide))
  (hclose : InIwahoriPower F (r - m)
    (g.val * A.matrix * (g⁻¹).val - (A.matrix + algebraMap F (Mat F) c)))

include hℓ hc hr hg hclose in
/-- Transport the entire expansion, retaining separately the field
error of the translation and its finer matrix error. -/
theorem translated_displacement (j : ℤ) (x : A.E) (hx : x - 1 ∈ lattice A.E j) :
    A.translate hp c x - x ∈ lattice A.E (ℓ+j) ∧
    InIwahoriPower F (r+j) (A.embedAt g x - A.embed (A.translate hp c x)) := by
  constructor
  · simpa only [map_sub, translate_one, sub_sub_sub_cancel_right] using
      A.translate_sub_mem hp c ℓ hℓ hc j _ hx
  let δ := A.β + algebraMap F A.E c
  have hlt : ord A.E A.β < ord A.E (algebraMap F A.E c) := by
    rw [A.beta_order]
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le ((mem_lattice A.E).mp hc)
  have hδ : ord A.E δ = ((-(m:ℤ):ℤ):WithTop ℤ) := by
    unfold δ
    rw [ord_add_eq_min A.E hlt.ne, min_eq_left hlt.le, A.beta_order]
  have hsub : InIwahoriPower F (r-m) (A.embedAt g A.β - A.embed δ) := by
    unfold δ
    rw [embedAt_apply, map_add, AlgHom.commutes]
    exact hclose
  have hall (y : A.E) (hy : y ∈ lattice A.E j) :
      InIwahoriPower F (r+j) (A.embedAt g y - A.embed (A.translate hp c y)) := by
    obtain ⟨a,rfl⟩ := StrictLayerTransfer.exists_expansion F A.E A.degree A.res m hp A.β A.order y
    have ht := (StrictLayerTransfer.transfer_sum F A.E A.E A.degree A.res
      (A.embedAt g) A.embed (A.unit_layer g hg) A.layer m hp A.β δ A.order hδ r hr hsub
      a j hy).2
    simp only [map_sum, map_smul, translate_pow, δ] at ht ⊢
    exact ht
  simpa only [map_sub, map_one, translate_one, sub_sub_sub_cancel_right] using hall _ hx

variable [Algebra.IsSeparable F A.E] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (had : A.IsAdapted ψ) (w : ℕ) (hdiff : A.HasDifferent w) (hw : 2*b ≤ w)

include hm hψ hdiff hw in
/-- Triviality of the trace phase with distinct depth thresholds on
the field and on the general matrix remainder. -/
theorem translated_phase_trivial (Z : Mat F) (a : A.E)
    (ha : a ∈ lattice A.E (2*(b:ℤ)+1))
    (hZ : InIwahoriPower F ((m:ℤ)+1) (Z - A.embed a)) :
    ψ.character (A.matrix * Z).trace = 1 := by
  have hβ : InIwahoriPower F (-(m:ℤ)) A.matrix :=
    (A.layer _ _).mpr ((mem_lattice A.E).mpr A.beta_order.ge)
  have htr := IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hβ hZ)
  have hf : (A.matrix * A.embed a).trace ∈ lattice F 1 := by
    change (A.embed A.β * A.embed a).trace ∈ _
    rw [← map_mul, show ∀ x : A.E, (A.embed x).trace = Algebra.trace F A.E x from
      trace_emb F A.E A.degree A.res A.pi A.uniformizer]
    have hx := mul_mem_lattice A.E ((mem_lattice A.E).mpr A.beta_order.ge) ha
    exact lattice_antitone F (by rw [CubicResidueData.ramification_three F A.E A.degree A.res]; norm_num; omega)
      (NonGaloisTraceLattice.trace_mem_lattice_floor_of_separable F A.E A.res
        A.pi A.uniformizer ((w:ℤ)+2) hdiff hx)
  apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
  rw [mul_sub, Matrix.trace_sub] at htr
  simpa only [sub_add_cancel] using add_mem_lattice F (lattice_antitone F (by omega :
    (1:ℤ) ≤ (-(m:ℤ) + (m+1) + 2) / 3) htr) hf

include hp hm hψ had hdiff hw in
/-- The field part has depth at least half the Swan exponent. A single
extra unit displacement in the matrix error exceeds the Swan exponent. -/
theorem translated_phase (j : ℕ) (hj : 0 < j)
    (y : A.Eˣ) (hy : y ∈ unitFiltration A.E j) (hyH : A.unitEmb y ∈ A.H)
    (X : Group3 F) (hX : X ∈ A.H) (a : A.E)
    (ha : a ∈ lattice A.E (2*(b:ℤ)))
    (hZ : InIwahoriPower F (2*(b:ℤ)) (X.val - A.embed (y:A.E) - A.embed a))
    (hZ' : InIwahoriPower F ((m:ℤ)+1-j) (X.val - A.embed (y:A.E) - A.embed a)) :
    A.θ ⟨X,hX⟩ / A.θ ⟨A.unitEmb y,hyH⟩ =
      ψ.character (A.matrix * (X.val - A.embed (y:A.E))).trace := by
  let Y := A.unitEmb y
  let D := X.val - Y.val
  let t := (↑(y⁻¹) : A.E) - 1
  have ht : t ∈ lattice A.E (j:ℤ) :=
    unit_displacement_mem A.E hj ((unitFiltration A.E j).inv_mem hy)
  have ht' : A.embed t = (Y⁻¹).val - 1 := by
    unfold t
    rw [map_sub, map_one]
    rfl
  have htM := (A.layer _ _).mpr ht
  have hD : InIwahoriPower F (2*(b:ℤ)) D := by
    change InIwahoriPower F _ (X.val - A.embed (y:A.E))
    simpa only [sub_add_cancel] using IwahoriUnits.add_mem F hZ ((A.layer _ _).mpr ha)
  have hXU : X*Y⁻¹ ∈ U F ((2*b:ℕ):ℤ) (by omega) := by
    have h0 : InIwahoriPower F 0 (Y⁻¹).val :=
      order_of_sub_one F (show 0 < (j:ℤ) by omega) (ht' ▸ htM)
    rw [mem_U, Units.val_mul]
    simpa only [D, sub_mul, Units.mul_inv, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      using IwahoriTraceDual.mul_mem F hD h0
  have hkill : ψ.character (A.matrix * (D * A.embed t)).trace = 1 := by
    refine A.translated_phase_trivial b hm ψ hψ w hdiff hw _ (a*t)
      (lattice_antitone A.E (by omega) (mul_mem_lattice A.E ha ht)) ?_
    rw [map_mul, ← sub_mul]
    exact inIwahoriPower_antitone F (by omega) (IwahoriTraceDual.mul_mem F hZ' htM)
  have hd : (X*Y⁻¹).val - 1 = D + D * A.embed t := by
    rw [ht', mul_sub, mul_one, add_sub_cancel, Units.val_mul]
    simp only [D, sub_mul, Units.mul_inv]
  rw [← map_div]
  change A.θ ⟨X*Y⁻¹,A.H.mul_mem hX (A.H.inv_mem hyH)⟩ =
    ψ.character (A.matrix * D).trace
  rw [had.2 (2*b) (by omega) (by omega) _ _ hXU, hd, mul_add, Matrix.trace_add,
    ContinuousAddChar.map_add_eq_mul, hkill, mul_one]

end GL3LLC.CubicParameter
