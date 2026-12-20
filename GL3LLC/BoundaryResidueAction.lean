import GL3LLC.LocalCorrectionCharacter
import LanglandsFirstMainLemma.Ramification.LowerGroups

/-!
# Galois action on residue fields

The canonical action by ring automorphisms fixes the lower residue
field. Its image is the whole residue Galois group, since any fixed
residue class has a fixed Teichmüller lift.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryResidueAction

variable (F T : Type*) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]

local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers T)

omit [Module.Finite F T] in
private theorem residue_base (x : ringOfIntegers F) :
    extensionResidueMap F T (residueMap F x) = residueMap T (ι₀ x) :=
  Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation T) x

theorem fixes_base (g : Gal(T/F)) (z : ResidueField F) :
    galoisResidueAction F T g (extensionResidueMap F T z) = extensionResidueMap F T z := by
  obtain ⟨x, rfl⟩ := residueMap_surjective F z
  rw [residue_base, galoisResidueAction_residue]
  apply congrArg (residueMap T)
  exact Subtype.ext (g.commutes (x : F))

/-- The action on residues over the lower residue field. -/
noncomputable def action :
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    Gal(T/F) →* (ResidueField T ≃ₐ[ResidueField F] ResidueField T) := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  refine { toFun := fun g => AlgEquiv.ofRingEquiv (f := galoisResidueAction F T g)
             (fixes_base F T g)
           map_one' := ?_
           map_mul' := ?_ }
  · ext x
    change galoisResidueAction F T 1 x = x
    rw [map_one]
    rfl
  · intro g h
    ext x
    change galoisResidueAction F T (g*h) x = galoisResidueAction F T g
      (galoisResidueAction F T h x)
    rw [map_mul, RingAut.mul_apply]

@[simp] theorem action_residue (g : Gal(T/F)) (x : ringOfIntegers T) :
    action F T g (residueMap T x) = residueMap T (galoisIntegerEquiv F T g x) := rfl

theorem action_reduce (g : Gal(T/F)) (x : T) (hx : x ∈ lattice T 0) :
    action F T g (reduce T x hx) = reduce T (g x) (by
      rwa [mem_lattice, ord_galoisConjugate, ← mem_lattice]) := rfl

theorem action_teichmuller (g : Gal(T/F)) (z : ResidueField T) :
    galoisIntegerEquiv F T g (teichmuller T z) = teichmuller T (action F T g z) := by
  letI := residueFieldFintype T
  apply LocalCorrectionCharacter.localRing_pow_root_unique (residueCard T)
    (Nat.cast_card_eq_zero (ResidueField T))
  · rw [← map_pow, teichmuller_pow_residueCard]
  · exact teichmuller_pow_residueCard T _
  · change residueMap T (galoisIntegerEquiv F T g (teichmuller T z)) =
      residueMap T (teichmuller T (action F T g z))
    rw [← action_residue, residueMap_teichmuller, residueMap_teichmuller]

theorem ker_action : (action F T).ker = lowerRamificationGroup F T 0 := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  rw [lowerRamificationGroup_zero_eq_ker_galoisResidueAction]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    exact RingEquiv.ext fun x => DFunLike.congr_fun h x
  · intro h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

variable [IsGalois F T]

/-- A fixed residue class descends by taking its unique Teichmüller lift. -/
theorem descent (z : ResidueField T) (hz : ∀ g : Gal(T/F), action F T g z = z) :
    ∃ y : ResidueField F, extensionResidueMap F T y = z := by
  have hfix (g : Gal(T/F)) : g (teichmuller T z : T) = (teichmuller T z : T) := by
    have he := action_teichmuller F T g z
    rw [hz] at he
    exact congrArg Subtype.val he
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have hx₀ : x ∈ ringOfIntegers F := by
    apply (Valuation.HasExtension.val_map_le_one_iff (ValuativeRel.valuation F)
      (ValuativeRel.valuation T) x).mp
    rw [hx]
    exact (teichmuller T z).property
  let a : ringOfIntegers F := ⟨x, hx₀⟩
  refine ⟨residueMap F a, ?_⟩
  rw [residue_base, show ι₀ a = teichmuller T z from Subtype.ext hx, residueMap_teichmuller]

theorem action_surjective : Function.Surjective (action F T) := by
  letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
  let H := (action F T).range
  have h : IntermediateField.fixedField H = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [IntermediateField.mem_fixedField_iff] at hz
    exact IntermediateField.mem_bot.mpr (descent F T z fun g => hz _ ⟨g,rfl⟩)
  apply MonoidHom.range_eq_top.mp
  change H = ⊤
  rw [← IntermediateField.fixingSubgroup_fixedField H, h, IntermediateField.fixingSubgroup_bot]

/-- Arithmetic Frobenius admits a lift to the local Galois group. -/
theorem exists_frobenius :
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    letI := residueFieldFintype F
    ∃ g : Gal(T/F), action F T g =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ResidueField F) (ResidueField T) :=
  action_surjective F T _

end GL3LLC.BoundaryResidueAction
