import GL3LLC.AutomorphicCharacterModel

/-!
# Field conjugation in the adapted cubic model

The field group preserves every Iwahori layer. Its action on the diagonal
digits of the graded layer is a rotation, so it preserves the sum-zero plane.
Since the field centralizes the multiplier β, the two traces in the
even-depth character model are invariant separately.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open Section17IwahoriPowers IwahoriUnits IwahoriDigits IwahoriPlane
open CubicIwahoriBasis GodementJacquet AutomorphicGaussian IwahoriGradedTrace

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private noncomputable def rotation (d : ℕ) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (IwahoriGradedTrace.rotate d) (Finite.injective_iff_bijective.mp (by
    intro i j he
    have he' := congrArg Fin.val he
    simp only [IwahoriGradedTrace.rotate] at he'
    apply Fin.ext
    omega))

/-- Conjugating a diagonal digit by a matrix whose two depths are opposite
permutes the coordinates modulo the radical. -/
theorem conj_diag_plane (T : Group3 F) (d : ℤ)
    (hT : InIwahoriPower F d T.val) (hi : InIwahoriPower F (-d) (T⁻¹).val)
    (x : Plane (ResidueField F)) :
    ∃ y : Plane (ResidueField F), InIwahoriPower F 1
      (T.val * diag F x.val * (T⁻¹).val - diag F y.val) := by
  rcases le_total d 0 with hn | hp
  · let n := (-d).toNat
    have he : (n : ℤ) = -d := by omega
    have hi' : InIwahoriPower F (n : ℤ) (T⁻¹).val := he.symm ▸ hi
    refine ⟨⟨x.val ∘ rotation n, (Equiv.sum_comp (rotation n) x.val).trans x.property⟩, ?_⟩
    have h := IwahoriTraceDual.mul_mem F hT (move_diag F n x.val hi')
    rw [show d + ((n : ℤ) + 1) = 1 by omega, mul_sub, ← mul_assoc, ← mul_assoc,
      Units.mul_inv, one_mul] at h
    exact h
  · let n := d.toNat
    have he : (n : ℤ) = d := by omega
    let y : Plane (ResidueField F) :=
      ⟨x.val ∘ (rotation n).symm, ((rotation n).symm.sum_comp x.val).trans x.property⟩
    have hT' : InIwahoriPower F (n : ℤ) T.val := he.symm ▸ hT
    have hy : y.val ∘ IwahoriGradedTrace.rotate n = x.val := by
      funext i
      exact congrArg x.val ((rotation n).symm_apply_apply i)
    refine ⟨y, ?_⟩
    have h := IwahoriUnits.neg_mem F (IwahoriTraceDual.mul_mem F (move_diag F n y.val hT') hi)
    rw [show (n : ℤ) + 1 + -d = 1 by omega, hy, sub_mul, mul_assoc, Units.mul_inv, mul_one,
      neg_sub] at h
    exact h

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

private theorem opposite_depths (t : Eˣ) :
    let T := embUnit F E hdeg hres pi hpi t
    ∃ d : ℤ, InIwahoriPower F d T.val ∧ InIwahoriPower F (-d) (T⁻¹).val := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr t.ne_zero)
  refine ⟨d, ?_, ?_⟩
  · rw [embUnit_val, emb_mem_iff, mem_lattice, hd]
  · rw [← map_inv, embUnit_val, emb_mem_iff, mem_lattice, Units.val_inv_eq_inv_val,
      ord_inv, ← hd]
    simp

theorem embUnit_conj_layer (t : Eˣ) (r : ℤ) (X : Mat F) (hX : InIwahoriPower F r X) :
    let T := embUnit F E hdeg hres pi hpi t
    InIwahoriPower F r (T.val * X * (T⁻¹).val) := by
  obtain ⟨d, hT, hi⟩ := opposite_depths F E hdeg hres pi hpi t
  have h := IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hT hX) hi
  rwa [show d + r + -d = r by omega] at h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conj_sub_one (T g : Group3 F) :
    (T * g * T⁻¹).val - 1 = T.val * (g.val - 1) * (T⁻¹).val := by
  rw [Units.val_mul, Units.val_mul, mul_sub, mul_one, sub_mul, Units.mul_inv]

theorem embUnit_conj_U (r : ℤ) (hr : 0 < r) (t : Eˣ) (g : Group3 F) (hg : g ∈ U F r hr) :
    let T := embUnit F E hdeg hres pi hpi t
    T * g * T⁻¹ ∈ U F r hr := by
  dsimp only
  rw [mem_U, conj_sub_one]
  exact embUnit_conj_layer F E hdeg hres pi hpi t r (g.val - 1) hg

theorem embUnit_conj_planeGroup (h : ℕ) (hh : 0 < h) (t : Eˣ) (g : Group3 F)
    (hg : g ∈ planeGroup F E hdeg hres pi hpi h hh) :
    let T := embUnit F E hdeg hres pi hpi t
    T * g * T⁻¹ ∈ planeGroup F E hdeg hres pi hpi h hh := by
  let T := embUnit F E hdeg hres pi hpi t
  let A := emb F E hdeg hres pi hpi ((pi : E) ^ h)
  obtain ⟨d, hT, hi⟩ := opposite_depths F E hdeg hres pi hpi t
  obtain ⟨x, hx⟩ := (mem_K_iff_sub F _ _ _ _ g).mp hg
  obtain ⟨y, hy⟩ := conj_diag_plane F T d hT hi x
  have hcomm : A * T.val = T.val * A := by
    unfold T A
    rw [embUnit_val, ← map_mul, ← map_mul, mul_comm]
  have h₁ := embUnit_conj_layer F E hdeg hres pi hpi t _ _ hx
  have h₂ := IwahoriTraceDual.mul_mem F (pow_mem F E hdeg hres pi hpi h) hy
  apply (mem_K_iff_sub F _ _ _ _ _).mpr
  refine ⟨y, ?_⟩
  rw [conj_sub_one]
  have hsum := IwahoriUnits.add_mem F h₁ h₂
  change InIwahoriPower F ((h : ℤ) + 1)
    (T.val * (g.val - 1 - A * diag F x.val) * (T⁻¹).val +
      A * (T.val * diag F x.val * (T⁻¹).val - diag F y.val)) at hsum
  rw [mul_sub, sub_mul, mul_sub A, ← mul_assoc A, ← mul_assoc A, hcomm,
    mul_assoc T.val A, sub_add_sub_cancel] at hsum
  exact hsum

/-- Conjugation by the field commutes with taking the trace against any
field multiplier, without a restriction on the depth of the matrix. -/
theorem trace_embUnit_conj (β : E) (t : Eˣ) (X : Mat F) :
    let T := embUnit F E hdeg hres pi hpi t
    let B := emb F E hdeg hres pi hpi β
    (B * (T.val * X * (T⁻¹).val)).trace = (B * X).trace := by
  let T := embUnit F E hdeg hres pi hpi t
  let B := emb F E hdeg hres pi hpi β
  have hcomm : B * T.val = T.val * B := by
    unfold T B
    rw [embUnit_val, ← map_mul, ← map_mul, mul_comm]
  change (B * (T.val * X * (T⁻¹).val)).trace = _
  rw [← mul_assoc, ← mul_assoc, hcomm, mul_assoc T.val B, Matrix.trace_mul_cycle,
    Units.inv_mul, one_mul]

theorem trace_embUnit_conj_sub_one (β : E) (t : Eˣ) (g : Group3 F) :
    let T := embUnit F E hdeg hres pi hpi t
    let B := emb F E hdeg hres pi hpi β
    (B * ((T * g * T⁻¹).val - 1)).trace = (B * (g.val - 1)).trace := by
  dsimp only
  rw [conj_sub_one]
  exact trace_embUnit_conj F E hdeg hres pi hpi β t _

theorem trace_embUnit_conj_sub_one_sq (β : E) (t : Eˣ) (g : Group3 F) :
    let T := embUnit F E hdeg hres pi hpi t
    let B := emb F E hdeg hres pi hpi β
    (B * ((T * g * T⁻¹).val - 1) ^ 2).trace = (B * (g.val - 1) ^ 2).trace := by
  let T := embUnit F E hdeg hres pi hpi t
  have hsq (X : Mat F) : (T.val * X * (T⁻¹).val) ^ 2 = T.val * X ^ 2 * (T⁻¹).val := by
    rw [sq, sq, mul_assoc (T.val * X), ← mul_assoc (T⁻¹).val, ← mul_assoc (T⁻¹).val,
      Units.inv_mul, one_mul, mul_assoc, mul_assoc, mul_assoc]
  dsimp only
  rw [conj_sub_one, hsq]
  exact trace_embUnit_conj F E hdeg hres pi hpi β t _

end GL3LLC.AutomorphicCubic
