import GL3LLC.FourierWeilLine

/-!
# Inertia invariants of totally ramified induction

The norm preserves valuations in residue degree one. Every translate of
the base coordinate on the invariant space is therefore evaluation of
the inducing character at a matching valuation. This gives both the
rank of the invariant space and the action of a degree-one element.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction
open scoped Classical GL3LLC.LocalWeil GL3LLC.CubicNormalOverfield

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  (hres : residueDegree F E = 1) (χ : LocalQuasiCharData E)

local notation "D" => frame F E
local notation "θ" => lift E χ.character
local notation "V" => induced F E χ.character
local notation "I" => inertiaFixed F V

private theorem exists_units_of_order (E : Type) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (z : ℤ) :
    ∃ u : Eˣ, ord E (u:E) = (z : WithTop ℤ) := by
  obtain ⟨x, hx⟩ := exists_ord_eq E z
  exact ⟨Units.mk0 x ((ord_ne_top_iff E).mp (by rw [hx]; exact WithTop.coe_ne_top)), hx⟩

include hres

private theorem degree_inclusion (h : W E) :
    Full.degree F ((D).i h) = Full.degree E h := by
  change Full.degree F (inclusion F E h) = _
  apply WithTop.coe_injective
  rw [Full.degree, Full.degree, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
    recMap_inclusion, coe_normUnits, ord_norm, hres, one_nsmul]

/-- Match the valuation of any Weil element by an element of the
stabilizer. The difference acts trivially on inertia invariants. -/
private theorem base_translate (g : W F) (u : Eˣ)
    (hu : ord E (u:E) = ord F (recMap F g : F)) (v : I) :
    (D).baseCoord θ ((V).ρ g v.val) = (χ.character u : ℂ) * (D).baseCoord θ v.val := by
  obtain ⟨s, hs⟩ := (reciprocity E).1 u
  have he : Full.degree F ((D).i s) = Full.degree F g := by
    rw [degree_inclusion F E hres]
    apply WithTop.coe_injective
    rw [Full.degree, Full.degree, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder, hs, hu]
  have hI : ((D).i s)⁻¹ * g ∈ inertia F := by
    rw [← Full.degree_zero_iff, Full.degree_mul, ← he, ← Full.degree_mul,
      inv_mul_cancel, Full.degree_one]
  have hv := (mem_inertiaFixed F V _).mp v.property _ ((mem_inertia F _).mp hI)
  have hh := congrArg ((V).ρ ((D).i s)) hv
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hh
  rw [hh]
  exact ((D).baseCoord_rep_i θ s v.val).trans (by rw [lift_apply, hs])

/-- Evaluation at the distinguished coset determines an invariant vector. -/
private theorem coord_injective :
    Function.Injective (((D).baseCoord θ).domRestrict I) := by
  intro v w h
  change (D).baseCoord θ v.val = (D).baseCoord θ w.val at h
  apply Subtype.ext
  apply ((D).basis θ).ext_elem
  intro y
  change ((D).basis θ).coord y v.val = ((D).basis θ).coord y w.val
  obtain ⟨u, hu⟩ := exists_units_of_order E (Full.degree F ((D).s y)⁻¹)
  rw [Full.degree, ← ord_coe_eq_unitOrder] at hu
  rw [← (D).baseCoord_rep_inv_s θ y, ← (D).baseCoord_rep_inv_s θ y]
  have he := base_translate F E hres χ _ u hu v
  rw [h] at he
  exact he.trans (base_translate F E hres χ _ u hu w).symm

omit hres in
private theorem unramified_equal (hχ : χ.conductor = 0) (a b : Eˣ)
    (h : unitOrder E a = unitOrder E b) : χ.character a = χ.character b := by
  have hu : a / b ∈ unitFiltration E χ.conductor := by
    rw [hχ, unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero,
      Units.val_div_eq_div_val, ord_div, ord_coe_eq_unitOrder, ord_coe_eq_unitOrder, h]
    norm_cast
    simp
  have hh := χ.isConductor.trivial _ hu
  rwa [map_div, div_eq_one] at hh


/-- For an unramified inducing character, the inverse degrees of the
section representatives give coordinates of a nonzero fixed vector. -/
private theorem exists_fixed (hχ : χ.conductor = 0) :
    ∃ v : V, v ∈ I ∧ v ≠ 0 := by
  choose t ht using exists_units_of_order E
  let p (y : Points F E) := t (-(Full.degree F ((D).s y)))
  have hp (y : Points F E) : unitOrder E (p y) = -(Full.degree F ((D).s y)) := by
    apply WithTop.coe_injective
    rw [← ord_coe_eq_unitOrder]
    exact ht _
  let v : V := ((D).basis θ).equivFun.symm (fun y => (χ.character (p y) : ℂ))
  have hv (y : Points F E) : ((D).basis θ).coord y v = (χ.character (p y) : ℂ) :=
    Module.Basis.coord_equivFun_symm _ _ _
  refine ⟨v, ?_, ?_⟩
  · intro g hg
    have hg0 := (Full.degree_zero_iff F g).mpr ((mem_inertia F g).mpr hg)
    apply ((D).basis θ).ext_elem
    intro z
    obtain ⟨y, rfl⟩ := MulAction.surjective g z
    change ((D).basis θ).coord (g • y) (((D).rep θ).ρ g v) = ((D).basis θ).coord (g • y) v
    rw [(D).coord_rep_smul, hv, hv, lift_apply, ← Units.val_mul, ← map_mul]
    apply congrArg Units.val
    apply unramified_equal E χ hχ
    have hu (a b : Eˣ) : unitOrder E (a * b) = unitOrder E a + unitOrder E b := by
      apply WithTop.coe_injective
      rw [WithTop.coe_add, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
        ← ord_coe_eq_unitOrder, Units.val_mul, ord_mul]
    rw [hu, hp, hp]
    have hm := congrArg (Full.degree F) ((D).s_mul_i_cocycle g y)
    rw [Full.degree_mul, Full.degree_mul, hg0, degree_inclusion F E hres] at hm
    change Full.degree E ((D).cocycle g y) + _ = _
    omega
  · intro hn
    have h := hv (D).x
    rw [hn] at h
    exact (χ.character _).ne_zero (h.symm.trans (map_zero _))

/-- The entire invariant space is detected on the base coset. -/
theorem induced_inertia_finrank :
    Module.finrank ℂ I = if χ.conductor = 0 then 1 else 0 := by
  split
  · rename_i hχ
    have hl := LinearMap.finrank_le_finrank_of_injective (coord_injective F E hres χ)
    rw [Module.finrank_self] at hl
    obtain ⟨v, hv, hn⟩ := exists_fixed F E hres χ hχ
    have hz : Module.finrank ℂ I ≠ 0 := by
      intro hh
      rw [Submodule.finrank_eq_zero.mp hh, Submodule.mem_bot] at hv
      exact hn hv
    exact le_antisymm hl (Nat.pos_of_ne_zero hz)
  · rename_i hχ
    obtain ⟨u, hu, hne⟩ := χ.isConductor.exists_ne_one_of_lt (Nat.pos_of_ne_zero hχ)
    rw [unitFiltration_zero, mem_unitGroup_iff_ord_eq_zero] at hu
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    let w : I := ⟨v, hv⟩
    have h := base_translate F E hres χ 1 u (by rw [hu, map_one, Units.val_one, ord_one]) w
    rw [map_one, Module.End.one_apply] at h
    have hz : (D).baseCoord θ w.val = 0 := by
      by_contra hn
      exact hne (Units.ext (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm)))
    have hw : w = 0 := coord_injective F E hres χ (hz.trans (map_zero _).symm)
    exact congrArg Subtype.val hw

/-- A degree-one Weil element acts on the fixed space by the inducing
character evaluated on any uniformizer of the extension. -/
theorem induced_inertia_action (g : W F) (h : ord F (recMap F g : F) = 1)
    (π : Eˣ) (hπ : ord E (π : E) = 1) :
    inertiaFixedAction F V g = (χ.character π : ℂ) • (LinearMap.id : Module.End ℂ I) := by
  apply LinearMap.ext
  intro v
  apply coord_injective F E hres χ
  change (D).baseCoord θ ((V).ρ g v.val) = (D).baseCoord θ ((χ.character π : ℂ) • v.val)
  exact (base_translate F E hres χ g π (hπ.trans h.symm) v).trans
    (map_smul ((D).baseCoord θ) (χ.character π : ℂ) v.val).symm

theorem induced_inertia_det (g : W F) (h : ord F (recMap F g : F) = 1)
    (π : Eˣ) (hπ : ord E (π : E) = 1) :
    LinearMap.det (-inertiaFixedAction F V g) =
      if χ.conductor = 0 then -(χ.character π : ℂ) else 1 := by
  erw [induced_inertia_action F E hres χ g h π hπ, ← neg_smul, LinearMap.det_smul,
    LinearMap.det_id, mul_one, induced_inertia_finrank F E hres χ]
  split <;> simp

end

end GL3LLC.Fourier
