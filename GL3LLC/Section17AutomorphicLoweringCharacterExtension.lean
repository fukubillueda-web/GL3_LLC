import GL3LLC.Section17AutomorphicLoweringCompletion

open GL3LLC
open LanglandsFirstMainLemma
open GL3LLC.BoundaryCharacterExtension
open GL3LLC.LocalCorrectionCharacter

namespace GL3LLC

universe u v w

/-!
# Canonical extension of the automorphic lowering character

The determinant calculation in `Section17AutomorphicLoweringCompletion` only
uses a character on the depth-`a` principal-unit layer.  The older local
certificate exposed its extension to all of `Fˣ` as a field.  Here the
extension is constructed from the already proved valuation-zero decomposition
of `Fˣ`: `characterFromUnitCharacter` is the unique multiplicative extension
of a character on `unitGroup F` after a value on a chosen uniformizer is
specified.  The restriction to the layer is kept explicit, because it is the
actual finite-quotient character calculation in the manuscript.
-/

section

variable {F : Type u} {X : Type v} {V : Type w}
variable [Field F] [CharZero F]
variable [ValuativeRel F] [TopologicalSpace F]
variable [IsNonarchimedeanLocalField F]
variable [Zero V] [MulAction ℂˣ V]

structure UnitLayerExtensionCertificate
    (D : AutomorphicLoweringLocalData (F := F) (X := X) (V := V)) where
  pi : ringOfIntegers F
  hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F)
  lambda : unitGroup F →* ℂˣ
  unit_layer : ∀ {y : F}, y ∈ D.depth D.a →
    D.onePlus y ∈ unitGroup F
  layer_value : ∀ {y : F} (hy : y ∈ D.depth D.a),
    lambda ⟨D.onePlus y, unit_layer hy⟩ = D.psi (D.b * y)

theorem canonical_unit_layer_extension
    (D : AutomorphicLoweringLocalData (F := F) (X := X) (V := V))
    (E : UnitLayerExtensionCertificate D) :
    ∃ chi : QuasiCharacter F, ∀ {y : F}, y ∈ D.depth D.a →
      chi (D.onePlus y) = D.psi (D.b * y) := by
  let chi : QuasiCharacter F :=
    characterFromUnitCharacter F E.pi E.hpi E.lambda 1
  refine ⟨chi, ?_⟩
  intro y hy
  rw [characterFromUnitCharacter_apply]
  rw [unitGroupUnitPart_of_mem_unitGroup F E.pi E.hpi
    (D.onePlus y) (E.unit_layer hy)]
  simpa using E.layer_value hy

theorem one_step_conductor_lowering_of_unit_layer
    (D : AutomorphicLoweringLocalData (F := F) (X := X) (V := V))
    (E : UnitLayerExtensionCertificate D) :
    ∃ chi : QuasiCharacter F,
      (D.twisting.act D.pi (quasiCharacterInv chi)).swanConductor <
        D.pi.swanConductor := by
  obtain ⟨chi, hchi⟩ := canonical_unit_layer_extension D E
  let D' : AutomorphicLoweringLocalData (F := F) (X := X) (V := V) :=
    { D with extension_of_finite_unit_character := ⟨chi, hchi⟩ }
  simpa [D'] using D'.one_step_conductor_lowering

end

end GL3LLC
