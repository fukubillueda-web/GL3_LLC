import GL3LLC.CubicDifferent
import GL3LLC.StrictIwahoriOrderRealization
import Mathlib.Tactic

/-!
# Coefficient depths for a compatible strict uniformizer

This file proves the valuation argument used implicitly in the manuscript
proof of `lem:strict-kappa-stability`.  If

`pi_E = a0 + a1 * beta + a2 * beta^2`,

then the three nonzero summands have pairwise distinct orders modulo three.
Consequently their sum has order equal to the minimum of their orders, and
the fact that `pi_E` is a uniformizer forces every nonzero summand to have
order at least one.

The final constructor has one interface with the standard common-order
realization: the left field embedding carries every valuation lattice into
the corresponding radical power.  No coefficient-depth assertion is part
of that interface.
-/

namespace GL3LLC.StrictCompatibleUniformizerDepth

open LanglandsFirstMainLemma
open GL3LLC.CubicDifferent
open GL3LLC.StrictIwahoriOrderRealization

/-- A three-term noncancellation lemma in the residue classes relevant to
`a0 + a1 * beta + a2 * beta^2`.  Zero summands are allowed. -/
theorem order_sum_eq_min_of_cubic_progressions
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (x0 x1 x2 : E) (m : ℤ)
    (hm : ¬ (3 : ℤ) ∣ m)
    (h0 : x0 = 0 ∨ ∃ r0 : ℤ,
      ord E x0 = (((3 * r0 : ℤ)) : WithTop ℤ))
    (h1 : x1 = 0 ∨ ∃ r1 : ℤ,
      ord E x1 = (((3 * r1 - m : ℤ)) : WithTop ℤ))
    (h2 : x2 = 0 ∨ ∃ r2 : ℤ,
      ord E x2 = (((3 * r2 - 2 * m : ℤ)) : WithTop ℤ)) :
    ord E (x0 + x1 + x2) =
      min (min (ord E x0) (ord E x1)) (ord E x2) := by
  have hmrem0 : m % 3 ≠ 0 := by
    intro hrem
    exact hm ((Int.dvd_iff_emod_eq_zero).2 hrem)
  have hmrem_nonneg : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hmrem_lt : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  have hmrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hmshape : (∃ q : ℤ, m = 3 * q + 1) ∨
      (∃ q : ℤ, m = 3 * q + 2) := by
    rcases hmrem with hrem | hrem
    · left
      refine ⟨m / 3, ?_⟩
      omega
    · right
      refine ⟨m / 3, ?_⟩
      omega
  rcases h0 with hx0 | ⟨r0, hr0⟩
  · subst x0
    rcases h1 with hx1 | ⟨r1, hr1⟩
    · subst x1
      simp
    · rcases h2 with hx2 | ⟨r2, hr2⟩
      · subst x2
        simp
      · have h12z : (3 * r1 - m : ℤ) ≠ 3 * r2 - 2 * m := by
          rcases hmshape with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega
        have h12 : ord E x1 ≠ ord E x2 := by
          rw [hr1, hr2]
          exact_mod_cast h12z
        simpa using (ord_add_eq_min E h12)
  · rcases h1 with hx1 | ⟨r1, hr1⟩
    · subst x1
      rcases h2 with hx2 | ⟨r2, hr2⟩
      · subst x2
        simp
      · have h02z : (3 * r0 : ℤ) ≠ 3 * r2 - 2 * m := by
          rcases hmshape with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega
        have h02 : ord E x0 ≠ ord E x2 := by
          rw [hr0, hr2]
          exact_mod_cast h02z
        simpa using (ord_add_eq_min E h02)
    · rcases h2 with hx2 | ⟨r2, hr2⟩
      · subst x2
        have h01z : (3 * r0 : ℤ) ≠ 3 * r1 - m := by
          rcases hmshape with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega
        have h01 : ord E x0 ≠ ord E x1 := by
          rw [hr0, hr1]
          exact_mod_cast h01z
        simpa using (ord_add_eq_min E h01)
      · rcases hmshape with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hlinear :
              ord E x1 =
                (((3 * (r1 - q - 1) + 2 : ℤ)) : WithTop ℤ) := by
            rw [hr1]
            congr 1
            omega
          have hquadratic :
              ord E x2 =
                (((3 * (r2 - 2 * q - 1) + 1 : ℤ)) : WithTop ℤ) := by
            rw [hr2]
            congr 1
            omega
          have h := three_residue_classes_order_eq_min E x1 x2 x0
            (r1 - q - 1) (r2 - 2 * q - 1) r0 hlinear hquadratic hr0
          calc
            ord E (x0 + x1 + x2) = ord E (x1 + x2 + x0) := by congr 1; ring
            _ = min (min (ord E x1) (ord E x2)) (ord E x0) := by
              simpa [hlinear, hquadratic, hr0] using h
            _ = min (min (ord E x0) (ord E x1)) (ord E x2) := by
              simp only [min_comm, min_left_comm]
        · have hlinear :
              ord E x1 =
                (((3 * (r1 - q - 1) + 1 : ℤ)) : WithTop ℤ) := by
            rw [hr1]
            congr 1
            omega
          have hquadratic :
              ord E x2 =
                (((3 * (r2 - 2 * q - 2) + 2 : ℤ)) : WithTop ℤ) := by
            rw [hr2]
            congr 1
            omega
          have h := three_residue_classes_order_eq_min E x2 x1 x0
            (r2 - 2 * q - 2) (r1 - q - 1) r0 hquadratic hlinear hr0
          calc
            ord E (x0 + x1 + x2) = ord E (x2 + x1 + x0) := by congr 1; ring
            _ = min (min (ord E x2) (ord E x1)) (ord E x0) := by
              simpa [hquadratic, hlinear, hr0] using h
            _ = min (min (ord E x0) (ord E x1)) (ord E x2) := by
              simp only [min_comm, min_left_comm]

/-- The manuscript's missing arithmetic deduction, stated as coefficient
order bounds in the extension field. -/
theorem coefficient_order_bounds
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a0 a1 a2 : F) (beta piE : E)
    (hram : ramificationIndex F E = 3)
    (hbeta : ord E beta = (((-m : ℤ)) : WithTop ℤ))
    (hpi : ord E piE = ((1 : ℤ) : WithTop ℤ))
    (hvalue : quadraticEval F E a0 a1 a2 beta = piE) :
    ((1 : ℤ) : WithTop ℤ) ≤ ord E (algebraMap F E a0) ∧
      (((m + 1 : ℤ)) : WithTop ℤ) ≤
        ord E (algebraMap F E a1) ∧
      (((2 * m + 1 : ℤ)) : WithTop ℤ) ≤
        ord E (algebraMap F E a2) := by
  let x0 : E := algebraMap F E a0
  let x1 : E := algebraMap F E a1 * beta
  let x2 : E := algebraMap F E a2 * (beta * beta)
  have hthreeNsmul (z : ℤ) :
      (3 : ℕ) • (z : WithTop ℤ) = (((3 * z : ℤ)) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul]
    norm_num
  have hquadraticWithTop (r : ℤ) :
      (((3 * r : ℤ)) : WithTop ℤ) +
          (((-m : ℤ)) : WithTop ℤ) + (((-m : ℤ)) : WithTop ℤ) =
        (((3 * r - 2 * m : ℤ)) : WithTop ℤ) := by
    norm_cast
    ring
  have optionalBaseOrder (a : F) :
      algebraMap F E a = 0 ∨ ∃ r : ℤ,
        ord E (algebraMap F E a) = (((3 * r : ℤ)) : WithTop ℤ) := by
    by_cases ha : a = 0
    · left
      simp [ha]
    · right
      have hfinite : ord F a ≠ ⊤ := (ord_ne_top_iff F).2 ha
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
      refine ⟨r, ?_⟩
      rw [ord_algebraMap F E, hram, ← hr]
      rw [hthreeNsmul]
  have h0 : x0 = 0 ∨ ∃ r0 : ℤ,
      ord E x0 = (((3 * r0 : ℤ)) : WithTop ℤ) := by
    simpa [x0] using optionalBaseOrder a0
  have h1 : x1 = 0 ∨ ∃ r1 : ℤ,
      ord E x1 = (((3 * r1 - m : ℤ)) : WithTop ℤ) := by
    rcases optionalBaseOrder a1 with ha1 | ⟨r1, hr1⟩
    · left
      simp [x1, ha1]
    · right
      refine ⟨r1, ?_⟩
      dsimp [x1]
      rw [ord_mul, hr1, hbeta]
      norm_cast
  have h2 : x2 = 0 ∨ ∃ r2 : ℤ,
      ord E x2 = (((3 * r2 - 2 * m : ℤ)) : WithTop ℤ) := by
    rcases optionalBaseOrder a2 with ha2 | ⟨r2, hr2⟩
    · left
      simp [x2, ha2]
    · right
      refine ⟨r2, ?_⟩
      dsimp [x2]
      rw [ord_mul, hr2, ord_mul, hbeta]
      rw [← add_assoc]
      exact hquadraticWithTop r2
  have hsum : ord E (x0 + x1 + x2) = ((1 : ℤ) : WithTop ℤ) := by
    rw [← hpi, ← hvalue]
    rfl
  have hminimum := order_sum_eq_min_of_cubic_progressions
    E x0 x1 x2 m hm h0 h1 h2
  have hx0 : ((1 : ℤ) : WithTop ℤ) ≤ ord E x0 := by
    rw [← hsum, hminimum]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hx1 : ((1 : ℤ) : WithTop ℤ) ≤ ord E x1 := by
    rw [← hsum, hminimum]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hx2 : ((1 : ℤ) : WithTop ℤ) ≤ ord E x2 := by
    rw [← hsum, hminimum]
    exact min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · simpa [x0] using hx0
  · by_cases ha1 : a1 = 0
    · simp [ha1]
    · obtain ⟨r1, hr1⟩ := (optionalBaseOrder a1).resolve_left (by simp [ha1])
      have hterm1 : ord E x1 =
          (((3 * r1 - m : ℤ)) : WithTop ℤ) := by
        dsimp [x1]
        rw [ord_mul, hr1, hbeta]
        norm_cast
      have hx1' : ((1 : ℤ) : WithTop ℤ) ≤
          (((3 * r1 - m : ℤ)) : WithTop ℤ) := by
        simpa only [hterm1] using hx1
      have hx1z : (1 : ℤ) ≤ 3 * r1 - m := by
        exact_mod_cast hx1'
      rw [hr1]
      exact_mod_cast (show m + 1 ≤ 3 * r1 by omega)
  · by_cases ha2 : a2 = 0
    · simp [ha2]
    · obtain ⟨r2, hr2⟩ := (optionalBaseOrder a2).resolve_left (by simp [ha2])
      have hterm2 : ord E x2 =
          (((3 * r2 - 2 * m : ℤ)) : WithTop ℤ) := by
        dsimp [x2]
        rw [ord_mul, hr2, ord_mul, hbeta]
        rw [← add_assoc]
        exact hquadraticWithTop r2
      have hx2' : ((1 : ℤ) : WithTop ℤ) ≤
          (((3 * r2 - 2 * m : ℤ)) : WithTop ℤ) := by
        simpa only [hterm2] using hx2
      have hx2z : (1 : ℤ) ≤ 3 * r2 - 2 * m := by
        exact_mod_cast hx2'
      rw [hr2]
      exact_mod_cast (show 2 * m + 1 ≤ 3 * r2 by omega)

/-- Lattice-membership form of `coefficient_order_bounds`. -/
theorem coefficient_lattice_memberships
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a0 a1 a2 : F) (beta piE : E)
    (hram : ramificationIndex F E = 3)
    (hbeta : ord E beta = (((-m : ℤ)) : WithTop ℤ))
    (hpi : ord E piE = ((1 : ℤ) : WithTop ℤ))
    (hvalue : quadraticEval F E a0 a1 a2 beta = piE) :
    algebraMap F E a0 ∈ lattice E 1 ∧
      algebraMap F E a1 ∈ lattice E (m + 1) ∧
      algebraMap F E a2 ∈ lattice E (2 * m + 1) := by
  simpa only [mem_lattice] using
    coefficient_order_bounds F E m hm a0 a1 a2 beta piE hram hbeta hpi hvalue

/-- The only standard common-order input needed to transport the proved
field-valued coefficient bounds into the ambient hereditary order. -/
structure LeftEmbeddingLatticeCompatibility
    (F E E' A : Type*)
    [Field F] [Field E] [Ring E'] [Ring A]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra F E'] [Algebra F A]
    (C : CitedCommonOrderData F E E' A) where
  leftEmbedding_lattice_mem : ∀ (r : ℤ) (x : E),
    x ∈ lattice E r → C.leftEmbedding x ∈ C.order.P r

/-- Construct the coefficient-depth package used by the common-order
substitution theorem from the proved field arithmetic and one standard
filtration-compatibility interface. -/
def compatibleUniformizerPolynomialOfValuation
    (F E E' A : Type*)
    [Field F] [Field E] [Ring E'] [Ring A]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Algebra F E'] [Algebra F A]
    (C : CitedCommonOrderData F E E' A)
    (H : LeftEmbeddingLatticeCompatibility F E E' A C)
    (hm : ¬ (3 : ℤ) ∣ C.m)
    (a0 a1 a2 : F) (piE : E)
    (hram : ramificationIndex F E = 3)
    (hbeta : ord E C.beta = (((-C.m : ℤ)) : WithTop ℤ))
    (hpi : ord E piE = ((1 : ℤ) : WithTop ℤ))
    (hvalue : quadraticEval F E a0 a1 a2 C.beta = piE) :
    CompatibleUniformizerPolynomial F E E' A C :=
  let h := coefficient_lattice_memberships
    F E C.m hm a0 a1 a2 C.beta piE hram hbeta hpi hvalue
  { a0 := a0
    a1 := a1
    a2 := a2
    constant_depth := by
      simpa using H.leftEmbedding_lattice_mem 1 (algebraMap F E a0) h.1
    linear_coefficient_depth := by
      simpa using H.leftEmbedding_lattice_mem
        (C.m + 1) (algebraMap F E a1) h.2.1
    quadratic_coefficient_depth := by
      simpa using H.leftEmbedding_lattice_mem
        (2 * C.m + 1) (algebraMap F E a2) h.2.2 }

end GL3LLC.StrictCompatibleUniformizerDepth
