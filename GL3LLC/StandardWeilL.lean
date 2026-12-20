import GL3LLC.RankThreeTwists
import GL3LLC.UnramifiedRectifier

/-!
# Standard local factors on the Weil side

The standard factor uses the determinant on inertia invariants. A geometric
Frobenius lift gives the usual factor, and any lift in the same inertia
coset gives the same determinant. For irreducibles of dimension greater
than one the invariant space vanishes, so this conclusion holds for any
Weil group element. The regular cubic inducing line remains ramified
after any character twist from the base.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

namespace LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The action of a Weil element on the subspace fixed by inertia. -/
noncomputable def inertiaFixedAction (V : FDRep ℂ (W F)) (Φ : W F) :
    Module.End ℂ (inertiaFixed F V) :=
  (V.ρ Φ).restrict (inertiaFixed_stable F V Φ)

/-- The inverse Euler determinant, evaluated at the specified Weil element.
For the standard local factor, take Φ to be a lift of geometric Frobenius. -/
noncomputable def standardL (V : FDRep ℂ (W F)) (Φ : W F) (s : ℂ) : ℂ :=
  (LinearMap.det (1 - (residueCard F : ℂ) ^ (-s) • inertiaFixedAction F V Φ))⁻¹

/-- The choice of lift within an inertia coset does not change the factor. -/
theorem standardL_eq_of_inertia (V : FDRep ℂ (W F)) (Φ Φ' : W F)
    (h : Φ⁻¹ * Φ' ∈ inertia F) (s : ℂ) :
    standardL F V Φ s = standardL F V Φ' s := by
  have he : inertiaFixedAction F V Φ = inertiaFixedAction F V Φ' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change V.ρ Φ v.val = V.ρ Φ' v.val
    have hv := (mem_inertiaFixed F V _).mp v.property _ ((mem_inertia F _).mp h)
    have hh := congrArg (V.ρ Φ) hv
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hh
    exact hh.symm
  rw [standardL, standardL, he]

/-- For an irreducible representation of dimension greater than one the
Euler determinant on inertia invariants is the empty determinant. -/
theorem standardL_eq_one (V : FDRep ℂ (W F)) (hi : Irreducible F V)
    (hdim : 1 < Module.finrank ℂ V) (Φ : W F) (s : ℂ) : standardL F V Φ s = 1 := by
  letI : Subsingleton (inertiaFixed F V) :=
    Submodule.subsingleton_iff_eq_bot.mpr (inertiaFixed_eq_bot F V hi hdim)
  rw [standardL, LinearMap.det_eq_one_of_subsingleton, inv_one]

/-- The rank-one factor, with π a uniformizer in the unramified formula. -/
noncomputable def lineL (ξ : LocalQuasiCharData F) (π : Fˣ) (s : ℂ) : ℂ :=
  if ξ.conductor = 0 then (1 - (ξ.character π : ℂ) * (residueCard F : ℂ) ^ (-s))⁻¹
  else 1

theorem lineL_eq_one (ξ : LocalQuasiCharData F) (hξ : 0 < ξ.conductor)
    (π : Fˣ) (s : ℂ) : lineL F ξ π s = 1 := by
  rw [lineL, if_neg hξ.ne']

theorem lineL_uniformizer (ξ : LocalQuasiCharData F) (π π' : Fˣ)
    (hπ : ord F (π:F) = 1) (hπ' : ord F (π':F) = 1) (s : ℂ) :
    lineL F ξ π s = lineL F ξ π' s := by
  by_cases hc : ξ.conductor = 0
  · have hu : π / π' ∈ unitFiltration F ξ.conductor := by
      rw [hc, unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val,
        ord_div, hπ, hπ']
      norm_cast
    have he := ξ.isConductor.trivial _ hu
    rw [map_div, div_eq_one] at he
    rw [lineL, lineL, he]
  · rw [lineL, lineL, if_neg hc, if_neg hc]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] (hdeg : Module.finrank F L = 3)
  (ξ : ContinuousQuasiChar L) (hξ : Regular F L ξ) (ν : ContinuousQuasiChar F)

include hdeg hξ

/-- Twisting a regular cubic line by a norm pullback preserves ramification. -/
theorem regular_lineL (π : Lˣ) (s : ℂ) :
    lineL L (canonicalLocalQuasiCharData L (ξ * ν.compNorm)) π s = 1 :=
  lineL_eq_one L _ (regular_conductor_pos F L hdeg _
    ((regular_mul_compNorm_iff F L ξ ν).mpr hξ)) π s

/-- The same vanishing of Euler terms on the induced side. -/
theorem regular_standardL (Φ : W F) (s : ℂ) :
    standardL F (MonomialInduction.twist (induced F L ξ) (lift F ν)) Φ s = 1 :=
  standardL_eq_one F _
    (CubicWeil.irreducible_twist F _ _ ((irreducible_induced_iff F L hdeg ξ).mpr hξ))
    (by rw [MonomialInduction.finrank_twist, induced_finrank, hdeg]; decide) Φ s

end LocalWeil

namespace RankThree

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem Weil.standardL_eq_one (R : Weil F) (Φ : W F) (s : ℂ) :
    standardL F R.rep Φ s = 1 :=
  LocalWeil.standardL_eq_one F R.rep R.irr (by rw [R.dim]; decide) Φ s

theorem Weil.standardL_twist (R : Weil F) (ν : ContinuousQuasiChar F) (Φ : W F) (s : ℂ) :
    standardL F (R.twist ν).rep Φ s = 1 :=
  (R.twist ν).standardL_eq_one Φ s

/-- The standard factor descended to isomorphism classes. -/
noncomputable def WeilClass.standardL (R : WeilClass F) (Φ : W F) (s : ℂ) : ℂ :=
  Quotient.lift (fun A : Weil F => LocalWeil.standardL F A.rep Φ s)
    (fun A B _ => (A.standardL_eq_one Φ s).trans (B.standardL_eq_one Φ s).symm) R

@[simp] theorem Weil.standardL_cls (R : Weil F) (Φ : W F) (s : ℂ) :
    R.cls.standardL Φ s = LocalWeil.standardL F R.rep Φ s := rfl

theorem WeilClass.standardL_twist (R : WeilClass F) (ν : ContinuousQuasiChar F)
    (Φ : W F) (s : ℂ) : (R.twist ν).standardL Φ s = 1 := by
  obtain ⟨A, rfl⟩ := Weil.cls_surjective R
  rw [← Weil.cls_twist, Weil.standardL_cls, Weil.standardL_twist]

end RankThree

end GL3LLC
