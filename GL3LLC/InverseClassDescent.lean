import GL3LLC.ClassicalRefinement
import GL3LLC.WeilRestrictionTwist

/-!
# Descent of the inverse refined Swan class

The two representatives upstairs differ by a principal unit. The valuation
formula for scalar extension reflects principal units, so the given base
representative has the same tame character evaluations as the refined class.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction ArtinTraceCharacter

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T]

/-- A scalar that becomes a principal unit was already a principal unit. -/
theorem principal_of_map (x : Fˣ)
    (hx : Units.map (algebraMap F T).toMonoidHom x ∈ unitFiltration T 1) :
    x ∈ unitFiltration F 1 := by
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice T 0, mem_lattice] at hx
  change ((1 : ℤ) : WithTop ℤ) ≤ ord T (algebraMap F T (x:F) - 1) at hx
  rw [← map_one (algebraMap F T), ← map_sub, ord_algebraMap] at hx
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice F 0, mem_lattice]
  by_contra! h
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (h.trans_le le_top))
  rw [← hz] at h hx
  norm_cast at h
  have hn : (z : WithTop ℤ) ≤ 0 := by norm_cast; omega
  exact (not_le.mpr (by norm_num : (0:WithTop ℤ) < ↑(1:ℤ)))
    (hx.trans (nsmul_nonpos hn _))

variable [Module.Finite F T] [Algebra.IsSeparable F T]

/-- Descent of a specified representative of the inverse refined Swan class
through a tame extension of degree prime to three. -/
theorem descend_class (hchar : residueCharacteristic F = 3) (ht : ¬ 3 ∣ Module.finrank F T)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
    (hw : irreducibleOnWildInertia F V) (hd : Module.finrank ℂ V = 3)
    (τ : FDRep ℂ (W T)) (hsτ : smooth T τ) (hiτ : Irreducible T τ)
    (hwτ : irreducibleOnWildInertia T τ) (hdτ : Module.finrank ℂ τ = 3)
    (i : restrict F T V ≅ τ) (a : Fˣ)
    (hτ : InverseClass T τ (traceAddCharData F T ψ) (Units.map (algebraMap F T).toMonoidHom a)) :
    InverseClass F V ψ a := by
  let φ := traceAddCharData F T ψ
  have hφ : φ.conductor = -1 := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  have hcharT : residueCharacteristic T = 3 := by
    letI : Algebra (ResidueField F) (ResidueField T) := (extensionResidueMap F T).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField F) (ResidueField T)).symm.trans hchar
  obtain ⟨b,hb,_⟩ := ClassicalRefinement.exists_class F hchar V hs hi hw hd ψ hψ
  obtain ⟨c,_,huniq⟩ := ClassicalRefinement.exists_class T hcharT τ hsτ hiτ hwτ hdτ φ hφ
  have hres := ClassicalRefinement.restrict_class F hchar V hs hi hw hd ψ hψ T ht b hb
  have hs' := smooth_restrict F T V hs
  have hb' : InverseClass T τ φ (Units.map (algebraMap F T).toMonoidHom b) := by
    intro η hη s
    rw [← epsilon_iso T _ _ (smooth_twist T _ η hs') (smooth_twist T _ η hsτ)
      (twistRestrictIso F T V τ i (lift T η)),
      ← epsilon_iso T _ _ hs' hsτ i]
    exact hres η hη s
  have hab : a / b ∈ unitFiltration F 1 := by
    apply principal_of_map F T
    rw [map_div, ← div_div_div_cancel_right _ _ c]
    exact (unitFiltration T 1).div_mem (huniq _ hτ) (huniq _ hb')
  intro η hη s
  have he := hη _ hab
  rw [map_div, div_eq_one] at he
  rw [he]
  exact hb η hη s

end GL3LLC.LocalWeil
