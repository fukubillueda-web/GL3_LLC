import GL3LLC.FourierConstantFamily

/-! Restricting an Artin–Schreier–Witt character under extension of the
constant field. The comparison of algebraic closures carries geometric
roots and their integer displacements to the corresponding data downstairs. -/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open LocalWeil LaurentConstants

noncomputable section

variable {k K : Type} [Field k] [Finite k] [Field K] [Finite K] (f : k →+* K) {n : ℕ}

local notation "F" => k⸨X⸩
local notation "E" => LaurentConstants.Extension f

private def down : Geometric K n →+* Geometric k n :=
  mapW (n + 1) (closureEquiv F E).toRingEquiv.toRingHom

omit [Finite k] in
private theorem down_injective : Function.Injective (down (n := n) f) := by
  intro x y he
  apply TruncatedWittVector.ext
  intro i
  apply (closureEquiv F E).injective
  exact congrArg (TruncatedWittVector.coeff i) he

omit [Finite k] in
private theorem down_surjective : Function.Surjective (down (n := n) f) := by
  intro y
  refine ⟨mapW (n + 1) (closureEquiv F E).symm.toRingEquiv.toRingHom y, ?_⟩
  apply TruncatedWittVector.ext
  intro i
  exact (closureEquiv F E).apply_symm_apply _

private theorem down_action (g : W K⸨X⸩) (y : Geometric K n) :
    down f (mapW (n + 1) g.val.toRingEquiv.toRingHom y) =
      mapW (n + 1) (inclusion F E g).val.toRingEquiv.toRingHom (down f y) := by
  apply TruncatedWittVector.ext
  intro i
  exact (inclusion_apply F E (show W E from g) (y.coeff i)).symm

private theorem displacement_iff (g : W K⸨X⸩) (y : Geometric K n) (z : ℕ) :
    Displacement (k := K) g y z ↔ Displacement (inclusion F E g) (down f y) z := by
  unfold Displacement
  rw [← (down_injective f).eq_iff, map_sub, map_natCast, down_action]

variable [CharP k 3] [CharP K 3]

omit [Finite k] in
private theorem down_frobenius (y : Geometric K n) :
    down f (mapW (n + 1) (frobenius (AlgebraicClosure K⸨X⸩) 3) y) =
      mapW (n + 1) (frobenius (AlgebraicClosure F) 3) (down f y) := by
  apply TruncatedWittVector.ext
  intro i
  exact map_pow (closureEquiv F E) (y.coeff i) 3

omit [Finite k] [CharP k 3] [CharP K 3] in
private theorem down_map (a : Vector k n) :
    down f (mapW (n + 1) (algebraMap K⸨X⸩ (AlgebraicClosure K⸨X⸩))
      (mapW (n + 1) (WittLift.map f) a)) =
      mapW (n + 1) (algebraMap F (AlgebraicClosure F)) a := by
  apply TruncatedWittVector.ext
  intro i
  change closureEquiv F E (algebraMap E (AlgebraicClosure E)
    (algebraMap F E (a.coeff i))) = algebraMap F (AlgebraicClosure F) (a.coeff i)
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

omit [Finite k] in
private theorem root_iff (a : Vector k n) (y : Geometric K n) :
    Root (mapW (n + 1) (WittLift.map f) a) y ↔ Root a (down f y) := by
  unfold Root
  rw [← (down_injective f).eq_iff, map_sub, down_frobenius, down_map]

/-- Restriction of the ASW pairing to the Weil group of the extended field. -/
theorem IsCharacter.baseChange {a : Vector k n} {Γ : ContinuousQuasiChar k⸨X⸩}
    (h : IsCharacter a Γ) :
    IsCharacter (mapW (n + 1) (WittLift.map f) a) (Fourier.baseChange f Γ) := by
  constructor
  · obtain ⟨x, hx⟩ := h.1
    obtain ⟨y, rfl⟩ := down_surjective f x
    exact ⟨y, (root_iff f a y).mpr hx⟩
  intro y hy g
  have hc := h.2 (down f y) ((root_iff f a y).mp hy) (inclusion F E g)
  obtain ⟨z, hz⟩ := hc.1
  refine ⟨⟨z, (displacement_iff f g y z).mpr hz⟩, ?_⟩
  intro t ht
  have he := hc.2 t ((displacement_iff f g y t).mp ht)
  rw [recMap_inclusion F E (show W E from g)] at he
  exact he

/-- The character of the extended Witt vector is the norm pullback. -/
theorem character_baseChange (a : Vector k n) :
    character (mapW (n + 1) (WittLift.map f) a) = Fourier.baseChange f (character a) :=
  (IsCharacter.baseChange f (character_spec a)).unique.symm

theorem represents_baseChange_iff (a : Vector k n) (Γ : ContinuousQuasiChar k⸨X⸩) :
    Represents (mapW (n + 1) (WittLift.map f) a) (Fourier.baseChange f Γ) ↔
      Represents a Γ := by
  unfold Represents
  rw [character_baseChange]
  exact Fourier.baseChange_trivial_iff f (Γ * (character a)⁻¹) 1

theorem Represents.baseChange {a : Vector k n} {Γ : ContinuousQuasiChar k⸨X⸩}
    (h : Represents a Γ) :
    Represents (mapW (n + 1) (WittLift.map f) a) (Fourier.baseChange f Γ) :=
  (represents_baseChange_iff f a Γ).mpr h

end

end GL3LLC.WittPolar
