import GL3LLC.BoundaryTameDescent
import LanglandsFirstMainLemma.Ramification.SymmetricBounds
import Mathlib.Tactic

/-!
# Tame norm coefficients

The manuscript's (16-8) is a coefficient statement, not a conductor-scaling
postulate.  This file separates the classical local-field input from the
coefficient arithmetic.  The classical input supplies the conjugates in a
normal overfield and their extended valuations.  The new theorem below then
uses the elementary-symmetric expansion and the ultrametric inequality.
-/

open scoped BigOperators

namespace GL3LLC.TameNormCoefficient

open LanglandsFirstMainLemma

private def intTop (n : ℤ) : WithTop ℤ := n

/-! ## The integer ceiling used in (16-8) -/

lemma integerCeilingDiv_le_of_le_mul {n z : ℤ} {e : ℕ} (he : 0 < e)
    (h : n ≤ (e : ℤ) * z) : integerCeilingDiv n e ≤ z := by
  have heZ : 0 < (e : ℤ) := by exact_mod_cast he
  unfold integerCeilingDiv
  rw [Int.ediv_le_iff_le_mul heZ, mul_comm z (e : ℤ)]
  omega

lemma integerCeilingDiv_nat (i j e : ℕ) (he : 0 < e) :
    integerCeilingDiv ((i : ℤ) * (j : ℤ)) e =
      ((i * j + e - 1) / e : ℕ) := by
  have hnum : 1 ≤ i * j + e := by omega
  unfold integerCeilingDiv
  rw [Int.natCast_ediv]
  congr 1
  rw [Nat.cast_sub hnum]
  push_cast
  ring

/-! ## Classical input, with no coefficient bound hidden in it -/

/--
The local-field part of the argument.  In applications, `L` is a normal
overfield containing all conjugates of `K/N`.  `ell` is the ramification
index of `L/K` and `e` is the ramification index of `K/N`, so the valuation
of a coefficient after embedding in `L` is scaled by `ell * e`.

The only valuation assertion here is the classical conjugate estimate.  No
statement about the valuation of an elementary symmetric coefficient is an
input: that is proved below.
-/
structure ClassicalTameConjugateInput
    (N K L I : Type*) [Field N] [Field K] [Field L]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra N K] [Algebra N L] [Fintype I] where
  degree : ℕ
  e : ℕ
  ell : ℕ
  e_pos : 0 < e
  ell_pos : 0 < ell
  coefficient : ℕ → K → N
  conjugate : K → I → L
  coefficient_eq_esymm : ∀ (i : ℕ) (x : K),
    algebraMap N L (coefficient i x) =
      (Finset.univ.val.map (conjugate x)).esymm i
  coefficient_scale : ∀ (c : N),
    ord L (algebraMap N L c) = (ell * e) • ord N c
  conjugate_depth : ∀ (x : K) (j : ℕ),
    (j : WithTop ℤ) ≤ ord K x →
      ∀ σ : I, intTop ((ell : ℤ) * (j : ℤ)) ≤
        ord L (conjugate x σ)

private theorem product_depth
    {N K L I : Type*} [Field N] [Field K] [Field L]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra N K] [Algebra N L] [Fintype I]
    (D : ClassicalTameConjugateInput N K L I)
    (x : K) (j : ℕ) (hx : (j : WithTop ℤ) ≤ ord K x)
    (t : Finset I) :
    intTop ((t.card : ℤ) * ((D.ell : ℤ) * (j : ℤ))) ≤
      ord L (∏ σ ∈ t, D.conjugate x σ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [intTop]
  | @insert σ t hσ ih =>
      have hσx := D.conjugate_depth x j hx σ
      rw [Finset.card_insert_of_notMem hσ,
        Finset.prod_insert hσ, ord_mul]
      have hmul := add_le_add hσx ih
      convert hmul using 1 <;>
        simp [intTop, add_mul, Nat.cast_add, Nat.cast_one] <;> abel

/-!
The coefficient bound is the new arithmetic theorem.  The proof is the
usual product-of-conjugates argument, expressed through the elementary
symmetric polynomial.  It works for every coefficient up to the extension
degree and does not assume the desired bound.
-/
theorem classicalTame_coefficient_bound
    {N K L I : Type*} [Field N] [Field K] [Field L]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra N K] [Algebra N L] [Fintype I]
    (D : ClassicalTameConjugateInput N K L I)
    (x : K) (j : ℕ) (hx : (j : WithTop ℤ) ≤ ord K x)
    (i : ℕ) (_hi : i ≤ D.degree) :
    (integerCeilingDiv ((i : ℤ) * (j : ℤ)) D.e : WithTop ℤ) ≤
      ord N (D.coefficient i x) := by
  classical
  have hprod (t : Finset I) :
      (t.card • intTop ((D.ell : ℤ) * (j : ℤ))) ≤
        ord L (∏ σ ∈ t, D.conjugate x σ) := by
    exact product_depth D x j hx t
  have hsum :
      intTop ((i : ℤ) * ((D.ell : ℤ) * (j : ℤ))) ≤
        ord L ((Finset.univ.val.map (D.conjugate x)).esymm i) := by
    rw [Finset.esymm_map_val]
    apply ord_sum L
    intro t ht
    have htcard : t.card = i := (Finset.mem_powersetCard.mp ht).2
    have htbound := hprod t
    rw [htcard] at htbound
    calc
      intTop ((i : ℤ) * ((D.ell : ℤ) * (j : ℤ))) =
          i • intTop ((D.ell : ℤ) * (j : ℤ)) := by
            change
              (↑((i : ℤ) * ((D.ell : ℤ) * (j : ℤ))) : WithTop ℤ) =
                i • (↑((D.ell : ℤ) * (j : ℤ)) : WithTop ℤ)
            rw [← WithTop.coe_nsmul ((D.ell : ℤ) * (j : ℤ)) i]
            congr 1
      _ ≤ ord L (∏ σ ∈ t, D.conjugate x σ) := htbound
  have hmap :
      intTop ((i : ℤ) * ((D.ell : ℤ) * (j : ℤ))) ≤
        ord L (algebraMap N L (D.coefficient i x)) := by
    rw [D.coefficient_eq_esymm i x]
    exact hsum
  rw [D.coefficient_scale] at hmap
  by_cases htop : ord N (D.coefficient i x) = ⊤
  · simp [htop]
  · obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hz] at hmap ⊢
    rw [← WithTop.coe_nsmul] at hmap
    unfold intTop at hmap
    simp only [WithTop.coe_le_coe] at hmap ⊢
    have hmul :
        (D.ell : ℤ) * ((i : ℤ) * (j : ℤ)) ≤
          (D.ell : ℤ) * ((D.e : ℤ) * z) := by
      simpa [nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm,
        mul_comm] using hmap
    have hellZ : 0 < (D.ell : ℤ) := by exact_mod_cast D.ell_pos
    have hbase : (i : ℤ) * (j : ℤ) ≤ (D.e : ℤ) * z :=
      (Int.mul_le_mul_left hellZ).mp hmul
    exact integerCeilingDiv_le_of_le_mul D.e_pos hbase

theorem classicalTame_coefficient_bound_nat
    {N K L I : Type*} [Field N] [Field K] [Field L]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra N K] [Algebra N L] [Fintype I]
    (D : ClassicalTameConjugateInput N K L I)
    (x : K) (j : ℕ) (hx : (j : WithTop ℤ) ≤ ord K x)
    (i : ℕ) (hi : i ≤ D.degree) :
    (((i * j + D.e - 1) / D.e : ℕ) : WithTop ℤ) ≤
      ord N (D.coefficient i x) := by
  have h := classicalTame_coefficient_bound D x j hx i hi
  rw [integerCeilingDiv_nat _ _ _ D.e_pos] at h
  exact h

/-! ## Actual norm coefficients and the expansion used by the manuscript -/

noncomputable def normCoefficient
    (N K : Type*) [Field N] [Field K] [Algebra N K]
    [Module.Free N K] [Module.Finite N K] (i : ℕ) (x : K) : N :=
  elementarySymmetric N K i x

theorem norm_expansion
    (N K : Type*) [Field N] [Field K] [Algebra N K]
    [Module.Free N K] [Module.Finite N K] (x : K) :
    norm N K (1 + x) =
      1 + ∑ i ∈ Finset.range (Module.finrank N K),
        normCoefficient N K (i + 1) x := by
  exact norm_one_add_eq_one_add_sum_elementarySymmetric N K x

/-! ## Galois local-field specialization

This specialization is included as a check that the abstract coefficient
proof is fed by actual norm/product-of-embeddings facts.  The arbitrary
separable case uses the same certificate with the normal closure supplied by
the classical tame-ramification theorem.
-/

private theorem infinite_local_field
    (N : Type*) [Field N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N] : Infinite N := by
  let f : ℤ → N := fun n => (exists_ord_eq N n).choose
  have hf : Function.Injective f := by
    intro m n hmn
    have hm := (exists_ord_eq N m).choose_spec
    have hn := (exists_ord_eq N n).choose_spec
    have hcoe : (m : WithTop ℤ) = (n : WithTop ℤ) :=
      hm.symm.trans ((congrArg (ord N) hmn).trans hn)
    exact WithTop.coe_injective hcoe
  exact Infinite.of_injective f hf

theorem galois_norm_coefficient_bound
    (N K : Type*) [Field N] [Field K]
    [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra N K] [ValuativeExtension N K]
    [Module.Free N K] [Module.Finite N K] [IsGalois N K]
    (e : ℕ) (he : 0 < e) (_hdegree : Module.finrank N K = e)
    (hram : ramificationIndex N K = e)
    (x : K) (j : ℕ) (hx : (j : WithTop ℤ) ≤ ord K x)
    (i : ℕ) (hi : i ≤ e) :
    (integerCeilingDiv ((i : ℤ) * (j : ℤ)) e : WithTop ℤ) ≤
      ord N (normCoefficient N K i x) := by
  letI : Infinite N := infinite_local_field N
  let D : ClassicalTameConjugateInput N K K (Gal(K / N)) := by
    refine
      { degree := e
        e := e
        ell := 1
        e_pos := he
        ell_pos := by omega
        coefficient := fun k y => normCoefficient N K k y
        conjugate := fun y (σ : Gal(K / N)) => σ y
        coefficient_eq_esymm := ?_
        coefficient_scale := ?_
        conjugate_depth := ?_ }
    · intro k y
      simpa [normCoefficient, galoisConjugates, galoisConjugate] using
        (algebraMap_elementarySymmetric_eq_esymm_galois N K k y)
    · intro c
      simpa [normCoefficient, hram] using (ord_algebraMap N K c)
    · intro y q hy σ
      simpa [intTop] using hy.trans_eq (ord_galoisConjugate N K σ y).symm
  simpa [D, normCoefficient, _hdegree] using
    classicalTame_coefficient_bound D x j hx i hi

/-! ## Boundary interface adapter

The boundary file stores natural-number valuations.  This constructor is a
small adapter for any concrete natural valuation model; the local-field
theorem above supplies the corresponding `WithTop ℤ` estimate before this
lossless interface conversion is made.
-/

def boundaryNormCoefficientData_of_bound
    {M N : Type*} (degree e : ℕ) (he : 0 < e)
    (coefficient : ℕ → M → N) (valM : M → ℕ) (valN : N → ℕ)
    (hbound : ∀ (i : ℕ) (x : M) (j : ℕ), i ≤ degree → j ≤ valM x →
      (i * j + e - 1) / e ≤ valN (coefficient i x)) :
    BoundaryTameDescent.NormCoefficientData M N := by
  exact
    { degree := degree
      ramificationIndex := e
      ramification_pos := he
      coefficient := coefficient
      valM := valM
      valN := valN
      coefficient_bound := hbound }

def tameNormPullbackData
    (e m b mT : ℕ) (he : 0 < e)
    (hscale : mT = e * m) (hboundary : mT = 4 * b) :
    BoundaryTameDescent.TameNormPullbackData :=
  { e := e
    m := m
    b := b
    mT := mT
    e_pos := he
    conductor_scale := hscale
    boundary_scale := hboundary
    normCoefficientDepth := fun _i _j => ( _i * _j + e - 1) / e
    normCoefficientDepth_eq := fun _ _ => rfl }

end GL3LLC.TameNormCoefficient
