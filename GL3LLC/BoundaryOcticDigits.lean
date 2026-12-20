import GL3LLC.BoundaryOcticOrder
import GL3LLC.CubicTwistResidue

/-!
# Initial forms of the boundary octic roots

For the nonzero middle coefficient in `lem:boundary-tame-splitting`,
scaling each squared root gives an integral unit. Its residue satisfies
the quartic in the squared leading coefficient. The ratios distinguish
the original roots and compare their squares.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryOcticDigits

open BoundaryOcticOrder BoundaryTameSplittingCompletion2 CubicTwistResidue

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T]
  (m h : ℕ) (hm : m = 2*h) (N s : F)
  (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (x : T) (hx : x ∈ (integralBoundaryOctic s N).rootSet T)
  (y : T) (hy : y ∈ (integralBoundaryOctic s N).rootSet T)

local notation "ι" => algebraMap F T
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers T)

include hm hN hs hϖ hx in
theorem square_order : ord T (x^2 * (ι (ϖ:F))^h) = 0 := by
  obtain ⟨_, hd, ho⟩ := root_order F T m N s hN (.inr ⟨h, hm, hs⟩) x
    ((mem_rootSet_iff s N x).mp hx)
  have hw : ramificationIndex F T * m = 2 * (h * ramificationIndex F T) := by
    rw [hm]
    ring
  rw [ord_mul, ord_pow, ord_pow, ho, ord_algebraMap, ord_uniformizer F hϖ]
  change 2 • (((-((ramificationIndex F T * m / 4 : ℕ):ℤ)) : ℤ) : WithTop ℤ) +
    h • ramificationIndex F T • ((1:ℤ) : WithTop ℤ) = ((0:ℤ) : WithTop ℤ)
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, ← Nat.cast_mul]
  norm_num
  omega

include hm hN hs hx hy in
theorem ratio_order : ord T (y/x) = 0 := by
  have hx' := root_order F T m N s hN (.inr ⟨h, hm, hs⟩) x ((mem_rootSet_iff s N x).mp hx)
  have hy' := root_order F T m N s hN (.inr ⟨h, hm, hs⟩) y ((mem_rootSet_iff s N y).mp hy)
  rw [ord_div, hy'.2.2, hx'.2.2]
  simp

noncomputable def squareUnit : ringOfIntegers T :=
  ⟨x^2 * (ι (ϖ:F))^h, (ord_nonneg_iff_mem_integer T _).mp
    (square_order F T m h hm N s hN hs ϖ hϖ x hx).ge⟩

noncomputable def ratioUnit : ringOfIntegers T :=
  ⟨y/x, (ord_nonneg_iff_mem_integer T _).mp
    (ratio_order F T m h hm N s hN hs x hx y hy).ge⟩

noncomputable def squareDigit : ResidueField T :=
  residueMap T (squareUnit F T m h hm N s hN hs ϖ hϖ x hx)

noncomputable def ratioDigit : ResidueField T :=
  residueMap T (ratioUnit F T m h hm N s hN hs x hx y hy)

theorem squareUnit_val : (squareUnit F T m h hm N s hN hs ϖ hϖ x hx : T) =
    x^2 * (ι (ϖ:F))^h := rfl

theorem ratioUnit_val : (ratioUnit F T m h hm N s hN hs x hx y hy : T) = y/x := rfl

theorem squareDigit_eq (a : ringOfIntegers T) (ha : (a:T) = x^2 * (ι (ϖ:F))^h) :
    squareDigit F T m h hm N s hN hs ϖ hϖ x hx = residueMap T a :=
  congrArg (residueMap T) (Subtype.ext ha.symm)

theorem ratioDigit_eq (a : ringOfIntegers T) (ha : (a:T) = y/x) :
    ratioDigit F T m h hm N s hN hs x hx y hy = residueMap T a :=
  congrArg (residueMap T) (Subtype.ext ha.symm)

theorem squareDigit_ne_zero : squareDigit F T m h hm N s hN hs ϖ hϖ x hx ≠ 0 := by
  rw [squareDigit, Ne, residueMap_eq_zero_iff, mem_lattice, squareUnit_val,
    square_order F T m h hm N s hN hs ϖ hϖ x hx]
  norm_num

theorem ratioDigit_ne_zero : ratioDigit F T m h hm N s hN hs x hx y hy ≠ 0 := by
  rw [ratioDigit, Ne, residueMap_eq_zero_iff, mem_lattice, ratioUnit_val,
    ratio_order F T m h hm N s hN hs x hx y hy]
  norm_num

private theorem residue_base (a : ringOfIntegers F) :
    residueMap T (ι₀ a) = extensionResidueMap F T (residueMap F a) :=
  (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
    (ValuativeRel.valuation F) (ValuativeRel.valuation T) a).symm

/-- Squaring and scaling turns the octic into an integral quartic. -/
theorem squareDigit_equation :
    let u := squareDigit F T m h hm N s hN hs ϖ hϖ x hx
    let S := residueMap F (leadingUnit F ϖ hϖ h s hs)
    let B := residueMap F (leadingUnit F ϖ hϖ m N hN)
    u^4 + (extensionResidueMap F T S)^3 * u + (extensionResidueMap F T B)^2 = 0 := by
  let U := squareUnit F T m h hm N s hN hs ϖ hϖ x hx
  let a := leadingUnit F ϖ hϖ h s hs
  let b := leadingUnit F ϖ hϖ m N hN
  have heq : U^4 + (ι₀ a)^3 * U + (ι₀ b)^2 = 0 := by
    apply Subtype.ext
    rw [Subring.coe_add, Subring.coe_add, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_pow, Subring.coe_pow]
    change (x^2 * (ι (ϖ:F))^h)^4 + (ι (s * (ϖ:F)^h))^3 * (x^2 * (ι (ϖ:F))^h) +
      (ι (N * (ϖ:F)^m))^2 = 0
    rw [map_mul, map_pow, map_mul, map_pow, hm, pow_mul]
    have he := (mem_rootSet_iff s N x).mp hx
    linear_combination (ι (ϖ:F))^(4*h) * he
  have h := congrArg (residueMap T) heq
  rw [map_add, map_add, map_mul, map_pow, map_pow, map_pow, map_zero,
    residue_base, residue_base] at h
  exact h

theorem ratioDigit_sq_mul :
    ratioDigit F T m h hm N s hN hs x hx y hy ^ 2 * squareDigit F T m h hm N s hN hs ϖ hϖ x hx =
      squareDigit F T m h hm N s hN hs ϖ hϖ y hy := by
  have hx0 := (root_order F T m N s hN (.inr ⟨h, hm, hs⟩) x
    ((mem_rootSet_iff s N x).mp hx)).1
  unfold ratioDigit squareDigit
  rw [← map_pow, ← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_pow, ratioUnit_val, squareUnit_val, squareUnit_val,
    ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hx0]

theorem ratioDigit_mul (z : T) (hz : z ∈ (integralBoundaryOctic s N).rootSet T) :
    ratioDigit F T m h hm N s hN hs x hx y hy * ratioDigit F T m h hm N s hN hs y hy z hz =
      ratioDigit F T m h hm N s hN hs x hx z hz := by
  have hy0 := (root_order F T m N s hN (.inr ⟨h, hm, hs⟩) y
    ((mem_rootSet_iff s N y).mp hy)).1
  unfold ratioDigit
  rw [← map_mul]
  apply congrArg (residueMap T)
  apply Subtype.ext
  rw [Subring.coe_mul, ratioUnit_val, ratioUnit_val, ratioUnit_val, mul_comm,
    div_mul_div_cancel₀ hy0]

variable [CharP (ResidueField F) 3]

theorem ratioDigit_eq_one_iff :
    ratioDigit F T m h hm N s hN hs x hx y hy = 1 ↔ y = x := by
  rw [ratioDigit, ← map_one (residueMap T), residueMap_eq_residueMap_iff,
    ratioUnit_val, Subring.coe_one]
  constructor
  · exact root_unique F T m N s hN (.inr ⟨h, hm, hs⟩) y
      ((mem_rootSet_iff s N y).mp hy) x ((mem_rootSet_iff s N x).mp hx)
  · intro he
    have hx0 := (root_order F T m N s hN (.inr ⟨h, hm, hs⟩) x
      ((mem_rootSet_iff s N x).mp hx)).1
    rw [he, div_self hx0, sub_self]
    exact zero_mem _

/-- Relative to a single root, the ratio digits distinguish all roots. -/
theorem ratioDigit_eq_iff (z : T) (hz : z ∈ (integralBoundaryOctic s N).rootSet T) :
    ratioDigit F T m h hm N s hN hs x hx y hy = ratioDigit F T m h hm N s hN hs x hx z hz ↔
      y = z := by
  rw [← ratioDigit_mul F T m h hm N s hN hs x hx y hy z hz, eq_comm,
    mul_eq_left₀ (ratioDigit_ne_zero F T m h hm N s hN hs x hx y hy),
    ratioDigit_eq_one_iff, eq_comm]

end GL3LLC.BoundaryOcticDigits
