import LanglandsFirstMainLemma.Ramification.TraceIdeals
import LanglandsFirstMainLemma.LocalField.MonogenicUniformizer
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic

set_option maxHeartbeats 100000

open LanglandsFirstMainLemma
open Polynomial

namespace CheckNonGaloisTraceLattice

open scoped Pointwise

private theorem ediv_bounds (n : ℤ) (e : ℕ) (he : 0 < e) :
    (n / (e : ℤ)) * (e : ℤ) ≤ n ∧
      n < (n / (e : ℤ) + 1) * (e : ℤ) := by
  have heZ : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
  constructor
  · exact Int.ediv_mul_le n heZ.ne'
  · exact (Int.ediv_lt_iff_lt_mul heZ).mp (by omega)

private theorem field_adjoin_eq_top_of_integer_adjoin_eq_top
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E]
    (π : ringOfIntegers E)
    (hgen : Algebra.adjoin (ringOfIntegers F) ({π} : Set (ringOfIntegers E)) = ⊤) :
    Algebra.adjoin F ({(π : E)} : Set E) = ⊤ := by
  rw [eq_top_iff]
  intro x _hx
  obtain ⟨a, b, _hb, hab⟩ :=
    IsFractionRing.div_surjective (ringOfIntegers E) x
  have hintegral (z : ringOfIntegers E) :
      (z : E) ∈ Algebra.adjoin F ({(π : E)} : Set E) := by
    have hz : z ∈ Algebra.adjoin (ringOfIntegers F)
        ({π} : Set (ringOfIntegers E)) := by
      rw [hgen]
      trivial
    exact Algebra.adjoin_induction (p := fun (z : ringOfIntegers E) _ ↦
        (z : E) ∈ Algebra.adjoin F ({(π : E)} : Set E))
      (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact Algebra.subset_adjoin (Set.mem_singleton (π : E)))
      (fun r ↦ by
        change algebraMap F E (r : F) ∈ Algebra.adjoin F ({(π : E)} : Set E)
        exact (Algebra.adjoin F ({(π : E)} : Set E)).algebraMap_mem (r : F))
      (fun u v _ _ hu hv ↦ by
        simpa only [Subring.coe_add] using
          (Algebra.adjoin F ({(π : E)} : Set E)).add_mem hu hv)
      (fun u v _ _ hu hv ↦ by
        simpa only [Subring.coe_mul] using
          (Algebra.adjoin F ({(π : E)} : Set E)).mul_mem hu hv)
      hz
  have ha : algebraMap (ringOfIntegers E) E a ∈
      Algebra.adjoin F ({(π : E)} : Set E) := by
    rw [congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) a]
    exact hintegral a
  have hb : algebraMap (ringOfIntegers E) E b ∈
      Algebra.adjoin F ({(π : E)} : Set E) := by
    rw [congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) b]
    exact hintegral b
  have hbInv : (algebraMap (ringOfIntegers E) E b)⁻¹ ∈
      Algebra.adjoin F ({(π : E)} : Set E) :=
    (Algebra.IsIntegral.isIntegral (algebraMap (ringOfIntegers E) E b)).inv_mem hb
  rw [← hab]
  simpa only [div_eq_mul_inv] using
    (Algebra.adjoin F ({(π : E)} : Set E)).mul_mem ha hbInv

private theorem integer_adjoin_toSubmodule_eq_lattice_zero
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (π : ringOfIntegers E)
    (hgen : Algebra.adjoin (ringOfIntegers F) ({π} : Set (ringOfIntegers E)) = ⊤) :
    (Algebra.adjoin (ringOfIntegers F) ({(π : E)} : Set E)).toSubmodule =
      (lattice E 0).restrictScalars (ringOfIntegers F) := by
  ext x
  constructor
  · intro hx
    exact Algebra.adjoin_induction (p := fun (z : E) _ ↦ z ∈ lattice E 0)
      (fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact (mem_lattice_zero_iff E).2 π.property)
      (fun r ↦ by
        have hr : (algebraMap (ringOfIntegers F) (ringOfIntegers E) r :
            ringOfIntegers E).1 ∈ ringOfIntegers E :=
          (algebraMap (ringOfIntegers F) (ringOfIntegers E) r).property
        apply (mem_lattice_zero_iff E).2
        rw [IsScalarTower.algebraMap_apply (ringOfIntegers F) F E]
        rw [congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers F)) r]
        simpa only [Valuation.HasExtension.val_algebraMap] using hr)
      (fun u v _ _ hu hv ↦ add_mem_lattice E hu hv)
      (fun u v _ _ hu hv ↦ by
        simpa only [zero_add] using mul_mem_lattice E hu hv)
      hx
  · intro hx
    let xO : ringOfIntegers E :=
      ⟨x, (mem_lattice_zero_iff E).1 hx⟩
    let inclusion : ringOfIntegers E →ₐ[ringOfIntegers F] E :=
      IsScalarTower.toAlgHom (ringOfIntegers F) (ringOfIntegers E) E
    have hxO : xO ∈ Algebra.adjoin (ringOfIntegers F)
        ({π} : Set (ringOfIntegers E)) := by
      rw [hgen]
      trivial
    have hxmap : inclusion xO ∈ Subalgebra.map inclusion
        (Algebra.adjoin (ringOfIntegers F) ({π} : Set (ringOfIntegers E))) :=
      ⟨xO, hxO, rfl⟩
    rw [AlgHom.map_adjoin_singleton] at hxmap
    have hinclusion (z : ringOfIntegers E) : inclusion z = (z : E) := by
      change algebraMap (ringOfIntegers E) E z = (z : E)
      exact congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) z
    rw [hinclusion xO, hinclusion π] at hxmap
    exact hxmap

theorem traceDual_lattice_zero_of_separable
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [Algebra.IsSeparable F E]
    (π : ringOfIntegers E)
    (hgen : Algebra.adjoin (ringOfIntegers F)
      ({π} : Set (ringOfIntegers E)) = ⊤)
    (D : ℤ)
    (hδord : ord E (Polynomial.aeval (π : E)
        (Polynomial.derivative (minpoly F (π : E)))) =
      (D : WithTop ℤ)) :
    Submodule.traceDual (ringOfIntegers F) F (lattice E 0) =
      lattice E (-D) := by
  letI : IsIntegralClosure (ringOfIntegers E) (ringOfIntegers F) E :=
    ringOfIntegers_isIntegralClosure F E
  let δ : E := Polynomial.aeval (π : E)
    (Polynomial.derivative (minpoly F (π : E)))
  have hδord' : ord E δ = (D : WithTop ℤ) := hδord
  have hδ0 : δ ≠ 0 := by
    exact (ord_ne_top_iff E).1 (by rw [hδord']; simp)
  have hfield : Algebra.adjoin F ({(π : E)} : Set E) = ⊤ :=
    field_adjoin_eq_top_of_integer_adjoin_eq_top F E π hgen
  have hπIntegral : IsIntegral (ringOfIntegers F) (π : E) := by
    have hπO : IsIntegral (ringOfIntegers F) π :=
      IsIntegralClosure.isIntegral (ringOfIntegers F) E π
    rw [← congrFun (Algebra.coe_algebraMap_ofSubsemiring (ringOfIntegers E)) π]
    exact hπO.algebraMap
  have hdual := traceForm_dualSubmodule_adjoin
    (ringOfIntegers F) F hfield hπIntegral
  have hadjoin := integer_adjoin_toSubmodule_eq_lattice_zero F E π hgen
  ext z
  change z ∈ (Submodule.traceDual (ringOfIntegers F) F (lattice E 0)).restrictScalars
      (ringOfIntegers F) ↔ z ∈ lattice E (-D)
  rw [Submodule.restrictScalars_traceDual, ← hadjoin, hdual, hadjoin]
  change z ∈ δ⁻¹ • (lattice E 0).restrictScalars (ringOfIntegers F) ↔
    z ∈ lattice E (-D)
  rw [Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero hδ0), inv_inv]
  change δ * z ∈ lattice E 0 ↔ z ∈ lattice E (-D)
  rw [mem_lattice, mem_lattice, ord_mul, hδord']
  by_cases hz : ord E z = ⊤
  · simp [hz]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hz
    rw [← hk]
    exact (show ((0 : ℤ) : WithTop ℤ) ≤
          (D : WithTop ℤ) + (k : WithTop ℤ) ↔
        ((-D : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ) by
      rw [← WithTop.coe_add]
      simp only [WithTop.coe_le_coe]
      omega)

theorem trace_mem_lattice_floor_of_traceDual
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    (D a : ℤ)
    (hdual : Submodule.traceDual (ringOfIntegers F) F (lattice E 0) =
      lattice E (-D))
    {x : E} (hx : x ∈ lattice E a) :
    Algebra.trace F E x ∈ lattice F ((a + D) /
      (ramificationIndex F E : ℤ)) := by
  let e : ℕ := ramificationIndex F E
  have he : 0 < e := ramificationIndex_pos F E
  let c : ℤ := (a + D) / (e : ℤ)
  have hbounds : c * (e : ℤ) ≤ a + D ∧
      a + D < (c + 1) * (e : ℤ) := by
    simpa only [c] using ediv_bounds (a + D) e he
  have htrace_mem : Algebra.trace F E x ∈ lattice F c := by
    rw [mem_lattice]
    have hmul : ∀ y : F, y ∈ lattice F (-c) →
        Algebra.trace F E x * y ∈ lattice F 0 := by
      intro y hy
      have hyE : algebraMap F E y ∈ lattice E (-a - D) := by
        rw [mem_lattice, ord_algebraMap]
        rw [mem_lattice] at hy
        have hsmul := nsmul_le_nsmul_right hy e
        have harith : -a - D ≤ (e : ℤ) * (-c) := by
          have hneg := neg_le_neg hbounds.1
          simpa [mul_neg, neg_mul, mul_comm, add_comm, add_left_comm, add_assoc] using hneg
        apply (WithTop.coe_le_coe.mpr harith).trans
        have hcoe : (((e : ℤ) * (-c) : ℤ) : WithTop ℤ) =
            e • ((-c : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul]
          congr 1
        rw [hcoe]
        exact hsmul
      have hyDual : algebraMap F E y ∈
          Submodule.traceDual (ringOfIntegers F) F (lattice E a) := by
        rw [mem_traceDual_iff_trace_mul_mem_lattice_zero F E]
        intro z hz
        have hprod : (algebraMap F E y) * z ∈ lattice E (-D) := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
            (mul_mem_lattice E hyE hz)
        have hprodDual : (algebraMap F E y) * z ∈
            Submodule.traceDual (ringOfIntegers F) F (lattice E 0) := by
          rw [hdual]
          exact hprod
        have htr :=
          (mem_traceDual_iff_trace_mul_mem_lattice_zero F E).1 hprodDual
            (1 : E) (by simp)
        simpa [Algebra.traceForm_apply] using htr
      have htr :=
        (mem_traceDual_iff_trace_mul_mem_lattice_zero F E).1 hyDual x hx
      rw [← Algebra.smul_def, map_smul] at htr
      change y * Algebra.trace F E x ∈ lattice F 0 at htr
      simpa only [mul_comm] using htr
    have hz := (mul_lattice_subset_iff F (c := Algebra.trace F E x)
      (m := 0) (n := -c)).1 hmul
    simpa using hz
  simpa [c, e] using htrace_mem

theorem trace_mem_lattice_floor_of_separable
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (π : ringOfIntegers E)
    (hπ : (ValuativeRel.valuation E).IsUniformizer (π : E))
    (D : ℤ)
    (hδord : ord E (Polynomial.aeval (π : E)
        (Polynomial.derivative (minpoly F (π : E)))) =
      (D : WithTop ℤ))
    {a : ℤ} {x : E} (hx : x ∈ lattice E a) :
    Algebra.trace F E x ∈ lattice F ((a + D) /
      (ramificationIndex F E : ℤ)) := by
  have hgen := algebra_adjoin_uniformizer_eq_top_of_residueDegree_eq_one
    F E hres π hπ
  have hdual := traceDual_lattice_zero_of_separable F E π hgen D hδord
  exact trace_mem_lattice_floor_of_traceDual F E D a hdual hx

theorem trace_mem_lattice_floor_of_separable_stationary
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [Algebra.IsSeparable F E]
    (hres : residueDegree F E = 1)
    (π : ringOfIntegers E)
    (hπ : (ValuativeRel.valuation E).IsUniformizer (π : E))
    (w : ℕ) (D : ℤ)
    (hD : D = (w : ℤ) + 2)
    (hδord : ord E (Polynomial.aeval (π : E)
        (Polynomial.derivative (minpoly F (π : E)))) =
      (D : WithTop ℤ))
    {a : ℤ} {x : E} (hx : x ∈ lattice E a) :
    Algebra.trace F E x ∈ lattice F ((a + (w : ℤ) + 2) /
      (ramificationIndex F E : ℤ)) := by
  have h := trace_mem_lattice_floor_of_separable F E hres π hπ D hδord hx
  rw [hD] at h
  simpa [add_assoc, add_comm, add_left_comm] using h

end CheckNonGaloisTraceLattice
