import GL3LLC.BoundaryOcticOrder
import GL3LLC.BoundaryResidueAction
import GL3LLC.BoundaryResidueRootPlane

/-!
# The actual leading plane in a boundary octic splitting field

Scaling the octic by an element of the common opposite root order
gives eight distinct nonzero roots after reduction. Together with zero
these exhaust the roots of the additive polynomial. The action on these
digits is the residue action corrected by the change of scale.
-/

open LanglandsFirstMainLemma Polynomial

namespace GL3LLC.BoundaryOcticPlane

open BoundaryOcticOrder BoundaryTameSplittingCompletion2 BoundaryTameDescent
open BoundaryResidueRootPlane BoundaryResidueAction

noncomputable section

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [CharP (ResidueField F) 3]
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)]
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ) : ℤ) : WithTop ℤ))

local notation "ι" => algebraMap F T
local notation "R" => Polynomial.rootSet (integralBoundaryOctic s N) T

omit [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] in
include hN hs in
theorem root_card : Fintype.card R = 8 := by
  rw [card_rootSet_eq_natDegree (BoundaryOcticOrder.separable F m N s hN hs)
    (IsSplittingField.splits T _), octic_natDegree]

include hN hs in
theorem four_dvd : 4 ∣ ramificationIndex F T * m := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card R by rw [root_card F T m N s hN hs]; decide)
  exact (root_order F T m N s hN hs x.val ((mem_rootSet_iff s N _).mp x.property)).2.1

include hN hs hℓ in
theorem scaledS_mem : ι s * ℓ^2 ∈ lattice T 0 := by
  have hd := four_dvd F T m N s hN hs
  rcases hs with hs | ⟨h, hm, hs⟩
  · simp [hs]
  have hw : ramificationIndex F T * m = 2 * (ramificationIndex F T * h) := by
    rw [hm]
    ring
  rw [mem_lattice, ord_mul, ord_algebraMap, hs, ord_pow, hℓ, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul,
    nsmul_eq_mul, mul_neg, ← Nat.cast_mul]
  norm_num
  omega

include hN hs hℓ in
theorem scaledB_order : ord T (ι N * ℓ^4) = 0 := by
  have hd := four_dvd F T m N s hN hs
  rw [ord_mul, ord_algebraMap, hN, ord_pow, hℓ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul,
    mul_neg, ← Nat.cast_mul]
  norm_num
  omega

def scaledS : ResidueField T :=
  reduce T (ι s * ℓ^2) (scaledS_mem F T m N s hN hs ℓ hℓ)

def scaledB : ResidueField T :=
  reduce T (ι N * ℓ^4) ((mem_lattice T).mpr (by rw [scaledB_order F T m N s hN hs ℓ hℓ]; simp))

local notation "S₀" => scaledS F T m N s hN hs ℓ hℓ
local notation "B₀" => scaledB F T m N s hN hs ℓ hℓ

private theorem reduce_ne_zero (x : T) (hx : x ∈ lattice T 0) (ho : ord T x = 0) :
    reduce T x hx ≠ 0 := by
  rw [reduce, Ne, residueMap_eq_zero_iff, mem_lattice]
  change ¬ (((1:ℤ):WithTop ℤ) ≤ ord T x)
  rw [ho]
  norm_num

theorem scaledB_ne_zero : B₀ ≠ 0 :=
  reduce_ne_zero T _ _ (scaledB_order F T m N s hN hs ℓ hℓ)

variable (x : (integralBoundaryOctic s N).rootSet T)

omit [CharP (ResidueField F) 3] [IsSplittingField F T (integralBoundaryOctic s N)] in
include hN hs hℓ in
theorem scaled_order : ord T (x.val * ℓ) = 0 := by
  rw [ord_mul, (root_order F T m N s hN hs x.val
    ((mem_rootSet_iff s N _).mp x.property)).2.2, hℓ, ← WithTop.coe_add, neg_add_cancel,
    WithTop.coe_zero]

/-- The leading digit in the common scale. -/
def digit : ResidueField T :=
  reduce T (x.val * ℓ) ((mem_lattice T).mpr (by rw [scaled_order F T m N s hN hs ℓ hℓ x]; simp))

local notation "D" => digit F T m N s hN hs ℓ hℓ

omit [CharP (ResidueField F) 3] [IsSplittingField F T (integralBoundaryOctic s N)] in
theorem digit_ne_zero : D x ≠ 0 :=
  reduce_ne_zero T _ _ (scaled_order F T m N s hN hs ℓ hℓ x)

theorem digit_equation : (D x)^8 + S₀^3 * (D x)^2 + B₀^2 = 0 := by
  unfold digit scaledS scaledB reduce
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add,
    ← map_zero (residueMap T)]
  apply congrArg (residueMap T)
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_zero]
  have hx := (mem_rootSet_iff s N _).mp x.property
  linear_combination ℓ^8 * hx

omit [IsSplittingField F T (integralBoundaryOctic s N)] in
theorem digit_injective : Function.Injective D := by
  intro x y he
  have hℓ₀ : ℓ ≠ 0 := (ord_ne_top_iff T).mp (by rw [hℓ]; exact WithTop.coe_ne_top)
  have hy₀ := (root_order F T m N s hN hs y.val
    ((mem_rootSet_iff s N _).mp y.property)).1
  apply Subtype.ext
  apply root_unique F T m N s hN hs x.val ((mem_rootSet_iff s N _).mp x.property)
    y.val ((mem_rootSet_iff s N _).mp y.property)
  rw [show x.val/y.val - 1 = (x.val*ℓ-y.val*ℓ) / (y.val*ℓ) by field_simp,
    div_mem_lattice_iff T _ _ 0 1 (scaled_order F T m N s hN hs ℓ hℓ y), zero_add]
  exact (residueMap_eq_residueMap_iff T _ _).mp he

private theorem exhaust {K : Type} [Field K] (p : K[X]) {α : Type} [Fintype α]
    (f : α → p.rootSet K) (hf : Function.Injective f) (hc : Fintype.card α = p.natDegree) :
    Function.Bijective f ∧ p.Splits := by
  classical
  have hle : Fintype.card (p.rootSet K) ≤ p.roots.card := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    simpa [aroots] using Multiset.toFinset_card_le p.roots
  have h := Fintype.card_le_of_injective f hf
  have hp := card_roots' p
  rw [Fintype.bijective_iff_injective_and_card, splits_iff_card_roots]
  exact ⟨⟨hf, by omega⟩, by omega⟩

private def octicDigit : (integralBoundaryOctic S₀ B₀).rootSet (ResidueField T) :=
  ⟨D x, (mem_rootSet_iff S₀ B₀ _).mpr (by
    simpa only [Algebra.algebraMap_self_apply] using digit_equation F T m N s hN hs ℓ hℓ x)⟩

private theorem octic_bijective :
    Function.Bijective (octicDigit F T m N s hN hs ℓ hℓ) ∧
    (integralBoundaryOctic S₀ B₀).Splits := by
  refine exhaust _ _ (fun x y he => digit_injective F T m N s hN hs ℓ hℓ
    (congrArg Subtype.val he)) ?_
  rw [root_card F T m N s hN hs, octic_natDegree]

private theorem nonzero_eq_octic {K : Type} [Field K] (a b : K) (hb : b ≠ 0) :
    (integralBoundaryOctic a b).rootSet K =
      {z : K | z ∈ (boundaryAdditivePolynomial a b).rootSet K ∧ z ≠ 0} := by
  ext z
  rw [Set.mem_setOf_eq, Polynomial.mem_rootSet_of_ne (boundaryAdditivePolynomial_monic a b).ne_zero,
    Polynomial.mem_rootSet_of_ne (octic_monic a b).ne_zero]
  change _ ↔ aeval z (integralBoundaryAdditivePolynomial a b) = 0 ∧ _
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic, map_mul, aeval_X]
  by_cases hz : z = 0
  · simp [hz, integralBoundaryOctic, hb]
  · simp [hz]

/-- Scaling identifies the local octic roots with the nonzero roots
of the additive equation over the residue field of the splitting field. -/
def digitEquiv : R ≃
    {z : ResidueField T // z ∈ (boundaryAdditivePolynomial S₀ B₀).rootSet (ResidueField T) ∧
      z ≠ 0} :=
  (Equiv.ofBijective _ (octic_bijective F T m N s hN hs ℓ hℓ).1).trans
    (Equiv.setCongr (nonzero_eq_octic S₀ B₀ (scaledB_ne_zero F T m N s hN hs ℓ hℓ)))

@[simp] theorem digitEquiv_apply :
    (digitEquiv F T m N s hN hs ℓ hℓ x).val = D x := rfl

theorem splits : (boundaryAdditivePolynomial S₀ B₀).Splits := by
  change (integralBoundaryAdditivePolynomial S₀ B₀).Splits
  rw [integralBoundaryAdditivePolynomial_eq_X_mul_octic]
  exact Splits.X.mul (octic_bijective F T m N s hN hs ℓ hℓ).2

theorem finrank [CharP (ResidueField T) 3] :
    Module.finrank (ZMod 3) (boundaryRootModule S₀ B₀) = 2 :=
  boundaryRootModule_finrank (scaledB_ne_zero F T m N s hN hs ℓ hℓ)
    (splits F T m N s hN hs ℓ hℓ)

/-- Galois permutation of the actual local roots. -/
def mapRoot (g : Gal(T/F)) (y : R) : R :=
  ⟨g y.val, by
    rw [Polynomial.mem_rootSet_of_ne (octic_monic s N).ne_zero, aeval_algHom_apply,
      (Polynomial.mem_rootSet.mp y.property).2, map_zero]⟩

variable [Module.Finite F T]

omit [CharP (ResidueField F) 3] in
include hℓ in
theorem scale_order (g : Gal(T/F)) : ord T (ℓ / g ℓ) = 0 := by
  rw [ord_div, ord_galoisConjugate, hℓ]
  simp

/-- Change of scale between an initial form and its conjugate. -/
def scaleFactor (g : Gal(T/F)) : ResidueField T :=
  reduce T (ℓ / g ℓ) ((mem_lattice T).mpr (by rw [scale_order F T m ℓ hℓ g]; simp))

omit [CharP (ResidueField F) 3] in
theorem scaleFactor_ne_zero (g : Gal(T/F)) : scaleFactor F T m ℓ hℓ g ≠ 0 :=
  reduce_ne_zero T _ _ (scale_order F T m ℓ hℓ g)

omit [IsSplittingField F T (integralBoundaryOctic s N)] [CharP (ResidueField F) 3] in
theorem digit_galois (g : Gal(T/F)) (y : R) :
    D (mapRoot F T N s g y) = action F T g (D y) * scaleFactor F T m ℓ hℓ g := by
  have hℓ₀ : ℓ ≠ 0 := (ord_ne_top_iff T).mp (by rw [hℓ]; exact WithTop.coe_ne_top)
  have hg : g ℓ ≠ 0 := (map_ne_zero_iff g g.injective).mpr hℓ₀
  unfold digit scaleFactor reduce
  rw [action_residue, ← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  change g y.val * ℓ = g (y.val * ℓ) * (ℓ / g ℓ)
  rw [map_mul]
  field_simp

/-- Fixing all the nonzero initial forms fixes the splitting field. -/
theorem faithful (g : Gal(T/F))
    (hg : ∀ y : R, action F T g (D y) * scaleFactor F T m ℓ hℓ g = D y) : g = 1 := by
  have he : g.toAlgHom = (1 : Gal(T/F)).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet T (integralBoundaryOctic s N))
    intro y hy
    have h := digit_injective F T m N s hN hs ℓ hℓ
      ((digit_galois F T m N s hN hs ℓ hℓ g ⟨y,hy⟩).trans (hg _))
    exact congrArg Subtype.val h
  exact AlgEquiv.ext fun a => DFunLike.congr_fun he a

variable [CharP (ResidueField T) 3]
local notation "V" => boundaryRootModule S₀ B₀

omit [Module.Finite F T] in
theorem digit_mem : D x ∈ V := by
  rw [mem_boundaryRootModule, boundaryAdditiveEquation]
  linear_combination D x * digit_equation F T m N s hN hs ℓ hℓ x

omit [Module.Finite F T] in
theorem zero_or_digit (a : V) : a.val = 0 ∨ ∃ y : R, D y = a.val := by
  by_cases ha : a.val = 0
  · exact Or.inl ha
  right
  have hr : a.val ∈ (boundaryAdditivePolynomial S₀ B₀).rootSet (ResidueField T) := by
    rw [Polynomial.mem_rootSet_of_ne (boundaryAdditivePolynomial_monic _ _).ne_zero]
    simpa [Polynomial.aeval_def, boundaryAdditivePolynomial_eval] using
      (mem_boundaryRootModule _ _ _).mp a.property
  obtain ⟨y, hy⟩ := (digitEquiv F T m N s hN hs ℓ hℓ).surjective ⟨a.val,hr,ha⟩
  exact ⟨y, congrArg Subtype.val hy⟩

private def planeMap (g : Gal(T/F)) : V →+ V where
  toFun a := ⟨action F T g a.val * scaleFactor F T m ℓ hℓ g, by
    rcases zero_or_digit F T m N s hN hs ℓ hℓ a with ha | ⟨y, hy⟩
    · rw [ha, map_zero, zero_mul]
      exact zero_mem _
    · rw [← hy, ← digit_galois F T m N s hN hs ℓ hℓ]
      exact digit_mem F T m N s hN hs ℓ hℓ _⟩
  map_zero' := by
    apply Subtype.ext
    change action F T g 0 * _ = 0
    rw [map_zero, zero_mul]
  map_add' a b := by
    apply Subtype.ext
    change action F T g (a.val+b.val) * _ = action F T g a.val * _ + action F T g b.val * _
    rw [map_add, add_mul]

private theorem planeMap_digit (g : Gal(T/F)) (y : R) :
    planeMap F T m N s hN hs ℓ hℓ g ⟨D y, digit_mem F T m N s hN hs ℓ hℓ y⟩ =
      ⟨D (mapRoot F T N s g y), digit_mem F T m N s hN hs ℓ hℓ _⟩ :=
  Subtype.ext (digit_galois F T m N s hN hs ℓ hℓ g y).symm

/-- The Galois representation over the prime field on the actual leading plane. -/
def planeAction : Gal(T/F) →* Module.End (ZMod 3) V where
  toFun g := (planeMap F T m N s hN hs ℓ hℓ g).toZModLinearMap 3
  map_one' := by
    apply LinearMap.ext
    intro a
    change planeMap F T m N s hN hs ℓ hℓ 1 a = a
    rcases zero_or_digit F T m N s hN hs ℓ hℓ a with ha | ⟨y, hy⟩
    · rw [show a = 0 from Subtype.ext ha, map_zero]
    · rw [show a = ⟨D y, digit_mem F T m N s hN hs ℓ hℓ y⟩ from Subtype.ext hy.symm, planeMap_digit]
      rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro a
    change planeMap F T m N s hN hs ℓ hℓ (g*h) a =
      planeMap F T m N s hN hs ℓ hℓ g (planeMap F T m N s hN hs ℓ hℓ h a)
    rcases zero_or_digit F T m N s hN hs ℓ hℓ a with ha | ⟨y, hy⟩
    · rw [show a = 0 from Subtype.ext ha, map_zero, map_zero, map_zero]
    · rw [show a = ⟨D y, digit_mem F T m N s hN hs ℓ hℓ y⟩ from Subtype.ext hy.symm,
        planeMap_digit, planeMap_digit, planeMap_digit]
      rfl

theorem planeAction_apply (g : Gal(T/F)) (a : V) :
    (planeAction F T m N s hN hs ℓ hℓ g a).val = action F T g a.val * scaleFactor F T m ℓ hℓ g := rfl

theorem planeAction_injective : Function.Injective (planeAction F T m N s hN hs ℓ hℓ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply faithful F T m N s hN hs ℓ hℓ g
  intro y
  let a : V := ⟨D y, digit_mem F T m N s hN hs ℓ hℓ y⟩
  exact congrArg (fun f : Module.End (ZMod 3) V => (f a).val) hg

end

end GL3LLC.BoundaryOcticPlane
