import GL3LLC.IwahoriUnits
import Mathlib.Topology.Instances.Matrix

/-!
# Compact open Iwahori layers and unit groups

Each matrix layer is a product of compact open fractional ideals. On a
positive layer the translation `X ↦ 1 + X` is a homeomorphism onto the
corresponding subgroup of GL₃ with its topology on units.
-/

open LanglandsFirstMainLemma GL3LLC.Section17IwahoriPowers

namespace GL3LLC.IwahoriTopology

open IwahoriUnits

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Fractional ideals are compact closed balls for the valuation. -/
theorem isCompact_lattice (n : ℤ) : IsCompact (lattice F n : Set F) := by
  obtain ⟨a, ha⟩ := exists_ord_eq F n
  have heq : (lattice F n : Set F) =
      {x : F | ValuativeRel.valuation F x ≤ ValuativeRel.valuation F a} := by
    ext x
    rw [SetLike.mem_coe, mem_lattice, ← ha, ord_le_ord_iff,
      Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F)]
    rfl
  rw [heq]
  exact IsNonarchimedeanLocalField.isCompact_closedBall F _

theorem isCompact_layer (r : ℤ) :
    IsCompact {X : Matrix (Fin 3) (Fin 3) F | InIwahoriPower F r X} :=
  isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
    isCompact_lattice F (entryDepth r i j)

theorem isOpen_layer (r : ℤ) :
    IsOpen {X : Matrix (Fin 3) (Fin 3) F | InIwahoriPower F r X} := by
  simp only [InIwahoriPower, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (lattice_isOpen F _).preimage (continuous_id.matrix_elem i j)

/-- Continuity in the topology on units includes continuity of the
inverse matrix. The determinant is nonzero throughout the positive layer. -/
theorem continuous_oneAdd (r : ℤ) (hr : 0 < r) :
    Continuous (fun X : {X : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F r X} =>
      oneAdd F r hr X.val X.property) := by
  have h : Continuous (fun X : {X : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F r X} =>
      (1 : Matrix (Fin 3) (Fin 3) F) + X.val) :=
    continuous_const.add continuous_subtype_val
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp only [Matrix.GeneralLinearGroup.coe_inv, oneAdd_val, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.matrix_det.inv₀ fun X => det_one_add_ne_zero F hr X.property).smul h.matrix_adjugate

/-- Coordinates on the positive Iwahori subgroup with its subspace topology. -/
noncomputable def oneAddHomeomorph (r : ℤ) (hr : 0 < r) :
    {X : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F r X} ≃ₜ U F r hr where
  toEquiv := oneAddEquiv F r hr
  continuous_toFun := (continuous_oneAdd F r hr).subtype_mk _
  continuous_invFun :=
    ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

theorem isCompact_U (r : ℤ) (hr : 0 < r) :
    IsCompact (U F r hr : Set (Matrix.GeneralLinearGroup (Fin 3) F)) := by
  haveI : CompactSpace {X : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F r X} :=
    isCompact_iff_compactSpace.mp (isCompact_layer F r)
  exact isCompact_iff_compactSpace.mpr (oneAddHomeomorph F r hr).compactSpace

theorem isOpen_U (r : ℤ) (hr : 0 < r) :
    IsOpen (U F r hr : Set (Matrix.GeneralLinearGroup (Fin 3) F)) :=
  (isOpen_layer F r).preimage (Units.continuous_val.sub (continuous_const (y := 1)))

end GL3LLC.IwahoriTopology
