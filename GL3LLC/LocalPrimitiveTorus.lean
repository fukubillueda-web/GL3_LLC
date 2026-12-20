import GL3LLC.LocalTypeWeights
import GL3LLC.LocalEllipticAction

/-!
# Regularity on the truncated torus

Verify both finite-character hypotheses used in the classical tables.
The order-zero part of any element is obtained by division by a base
scalar. At every higher level we exhibit a nonscalar residue label.
-/
open LanglandsFirstMainLemma
namespace GL3LLC.LocalUnram

open RankThree LocalWeil ArtinTraceCharacter BoundaryCharacterAction
open scoped Classical
noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

local notation "k" => ResidueField F
local notation "l" => ResidueField L

structure Primitive (χ : LocalQuasiCharData L) : Prop where
  orbit : ∀ (hm : 0 < χ.conductor) (g : L ≃ₐ[F] L), g ≠ 1 →
    ∃ t, invUnit L χ (EllipticCoord.act F L g χ hm t) ≠ invUnit L χ t
  strong : ∀ (hm : 1 < χ.conductor) (π : Fˣ) (_hπ : ord F (π:F) = 1)
    (hp : ord L (baseUnit F L π:L) = 1)
    (ψ : LocalAddCharData F), ψ.conductor = 0 →
    ∃ a : lˣ, Top.Label L χ.conductor hm (baseUnit F L π) hp
      (traceAddCharData F L ψ) χ.character a ∧ nonscalarResidue k l a

variable (he : ramificationIndex F L = 1)
  (χ : LocalQuasiCharData L) (hm : 0 < χ.conductor)
  (g : L ≃ₐ[F] L)

local notation "m₀" => LocalQuasiCharData.conductor χ
local notation "q₀" => unitFiltrationQuotientMk L (Nat.zero_le m₀)
local notation "s₀" => EllipticCoord.act F L g χ hm
local notation "σ" => Units.map g.toAlgHom.toMonoidHom

omit [IsGalois F L] in
theorem regular_unit (u : unitFiltration L 0) :
    invUnit L χ (s₀ (q₀ u)) = ((pull g χ.character u.val):ℂ)⁻¹ := by
  let v : unitFiltration L 0 := ⟨σ u.val, by
    apply (mem_unitGroup_iff_ord_eq_zero L _).mpr
    change ord L (g (u.val:L)) = _
    rw [ord_galoisConjugate F L]
    exact (mem_unitGroup_iff_ord_eq_zero L _).mp u.property⟩
  have hv : s₀ (q₀ u) = q₀ v := by
    apply (Skew.torus L χ hm).injective
    apply Units.ext
    rw [EllipticCoord.act_val,Skew.torus_val,Skew.torus_val,
      Top.coordinate_mk,Top.coordinate_mk,DVR.sigma_red]
    rfl
  rw [hv,invUnit,quasiCharOnUnitQuotient_mk]
  rfl

omit [IsGalois F L] in
include he in
theorem finite_regular (hr : Regular F L χ.character) (hg : g ≠ 1) :
    ∃ t, invUnit L χ (s₀ t) ≠ invUnit L χ t := by
  by_contra! h
  apply hr g hg
  apply ContinuousMonoidHom.ext
  intro u
  obtain ⟨a, ha⟩ := exists_ord_eq F (unitOrder L u)
  have hne : a ≠ 0 := (ord_ne_top_iff F).mp (by rw [ha]; exact WithTop.coe_ne_top)
  let v := baseUnit F L (Units.mk0 a hne)
  have hu : ord L (↑(u / v) : L) = 0 := by
    rw [Units.val_div_eq_div_val, ord_div]
    change ord L (u : L) - ord L (algebraMap F L a) = 0
    rw [ord_algebraMap, he, one_nsmul, ha, ord_coe_eq_unitOrder,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  let t : unitFiltration L 0 := ⟨u/v,(mem_unitGroup_iff_ord_eq_zero L _).mpr hu⟩
  have hh := h (q₀ t)
  rw [regular_unit, invUnit, quasiCharOnUnitQuotient_mk, inv_inj] at hh
  have h' : pull g χ.character (u/v) = χ.character (u/v) := Units.ext hh
  have hfix : pull g χ.character v = χ.character v :=
    congrArg χ.character (show σ v = v from Units.ext (g.commutes a))
  rw [map_div,map_div,hfix] at h'
  exact div_left_inj.mp h'

include he in
theorem primitive (θ : Reg F L) (hθ : Minimal F L θ) : Primitive F L (data F L θ) where
  orbit := fun hm g => finite_regular F L he _ hm g θ.property
  strong := by
    intro h π hπ hp ψ hψ
    have hφ := (trace_conductor F L he ψ).trans hψ
    obtain ⟨a,ha⟩ := Top.label L _ h _ hp _ hφ θ.val rfl
    exact ⟨a,ha,Top.nonscalar F _ h π hπ ψ hψ L he hp θ hθ rfl a ha⟩

end
end GL3LLC.LocalUnram
