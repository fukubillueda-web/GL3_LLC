import GL3LLC.CubicMinimalGenerator
import GL3LLC.IwahoriFourier

/-!
# Transferring cubic field layers under a change of parameter

The powers `1, β, β²` are a basis. Their orders are distinct modulo
three, so each term of an expansion lies at least as deep as its sum.
Evaluating the same coefficients at a nearby parameter preserves that
depth and changes the matrix by the relative precision of the parameters.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictLayerTransfer

open GodementJacquet Section17IwahoriPowers CubicResidueData

variable (F E D : Type) [Field F] [Field E] [Field D]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel D] [TopologicalSpace D] [IsNonarchimedeanLocalField D]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra F D]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (e : E →ₐ[F] Mat F) (f : D →ₐ[F] Mat F)
  (he : ∀ r x, InIwahoriPower F r (e x) ↔ x ∈ lattice E r)
  (hf : ∀ r y, InIwahoriPower F r (f y) ↔ y ∈ lattice D r)
  (m : ℕ) (hprime : ¬ 3 ∣ m) (β : E) (δ : D)
  (hβ : ord E β = ((-(m : ℤ) : ℤ) : WithTop ℤ))
  (hδ : ord D δ = ((-(m : ℤ) : ℤ) : WithTop ℤ))
  (l : ℤ) (hl : 0 < l) (hsub : InIwahoriPower F (l - m) (e β - f δ))

include hdeg hres hprime hβ in
/-- Every source element has a quadratic expansion in the given parameter. -/
theorem exists_expansion (x : E) : ∃ a : Fin 3 → F, x = ∑ i, a i • β ^ i.val := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral β)
    (CubicMinimalGenerator.adjoin_eq_top F E hdeg hres m hprime β hβ)
  let b := p.basis.reindex (finCongr (p.finrank.symm.trans hdeg))
  have hb (i : Fin 3) : b i = β ^ i.val := by
    unfold b
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  exact ⟨fun i => b.repr x i, by simpa only [hb] using (b.sum_repr x).symm⟩

include hdeg hres hβ in
private theorem term_order (a : F) (i : Fin 3) (n : ℤ) (ha : ord F a = (n : WithTop ℤ)) :
    ord E (a • β ^ i.val) = ((3*n - (i.val : ℤ)*m : ℤ) : WithTop ℤ) := by
  rw [Algebra.smul_def, ord_mul, ord_algebraMap, ramification_three F E hdeg hres,
    ha, ord_pow, hβ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

include hdeg hres hprime hβ in
private theorem distinct_orders (a b : F) (i k : Fin 3) (hik : i ≠ k)
    (heq : ord E (a • β ^ i.val) = ord E (b • β ^ k.val)) :
    ord E (b • β ^ k.val) = ⊤ := by
  by_cases ha : a = 0
  · rw [← heq, ha, zero_smul, ord_zero]
  by_cases hb : b = 0
  · rw [hb, zero_smul, ord_zero]
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr ha)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hb)
  rw [term_order F E hdeg hres m β hβ a i u hu.symm,
    term_order F E hdeg hres m β hβ b k v hv.symm, WithTop.coe_eq_coe] at heq
  exfalso
  fin_cases i <;> fin_cases k <;> norm_num at heq hik <;> omega

private theorem ord_add_min (x y : E) (h : ord E x = ord E y → ord E y = ⊤) :
    ord E (x + y) = min (ord E x) (ord E y) := by
  by_cases heq : ord E x = ord E y
  · simp [(ord_eq_top_iff E).mp (h heq)]
  exact ord_add_eq_min E heq

include hdeg hres hprime hβ in
/-- There is no cancellation between distinct nonzero terms in this basis. -/
theorem terms_mem (a : Fin 3 → F) (r : ℤ) (hx : (∑ i, a i • β ^ i.val) ∈ lattice E r)
    (i : Fin 3) : a i • β ^ i.val ∈ lattice E r := by
  let t (k : Fin 3) := a k • β ^ k.val
  have hd (j k : Fin 3) (hjk : j ≠ k) : ord E (t j) = ord E (t k) → ord E (t k) = ⊤ :=
    distinct_orders F E hdeg hres m hprime β hβ (a j) (a k) j k hjk
  have h01 := ord_add_min E _ _ (hd 0 1 (by decide))
  have h012 : ord E (t 0 + t 1) = ord E (t 2) → ord E (t 2) = ⊤ := by
    rw [h01]
    rcases min_choice (ord E (t 0)) (ord E (t 1)) with h | h
    · rw [h]
      exact hd 0 2 (by decide)
    · rw [h]
      exact hd 1 2 (by decide)
  change (∑ k, t k) ∈ lattice E r at hx
  rw [Fin.sum_univ_three, mem_lattice, ord_add_min E _ _ h012, h01,
    le_min_iff, le_min_iff] at hx
  rw [mem_lattice]
  fin_cases i
  · exact hx.1.1
  · exact hx.1.2
  · exact hx.2

omit [ValuativeExtension F E] [Module.Finite F E] in
include he hf hβ hδ hsub in
private theorem powers_close (i : Fin 3) :
    InIwahoriPower F (l - (i.val : ℤ)*m) (e β ^ i.val - f δ ^ i.val) := by
  have hB : InIwahoriPower F (-(m : ℤ)) (e β) := (he _ _).mpr ((mem_lattice E).mpr hβ.ge)
  have hC : InIwahoriPower F (-(m : ℤ)) (f δ) := (hf _ _).mpr ((mem_lattice D).mpr hδ.ge)
  fin_cases i
  · simp only [pow_zero, sub_self]
    intro a b
    simp
  · simpa using hsub
  · change InIwahoriPower F (l - ((2 : ℕ) : ℤ)*m) (e β ^ 2 - f δ ^ 2)
    have h1 := IwahoriTraceDual.mul_mem F hB hsub
    have h2 := IwahoriTraceDual.mul_mem F hsub hC
    rw [show -(m : ℤ) + (l - m) = l - ((2 : ℕ) : ℤ)*m by omega] at h1
    rw [show l - m + -(m : ℤ) = l - ((2 : ℕ) : ℤ)*m by omega] at h2
    simpa only [pow_two, mul_sub, sub_mul, sub_add_sub_cancel] using IwahoriUnits.add_mem F h1 h2

include hdeg hres he hf hβ hδ hsub in
private theorem term_close (a : F) (i : Fin 3) (r : ℤ) (ha : a • β ^ i.val ∈ lattice E r) :
    InIwahoriPower F (l+r) (e (a • β ^ i.val) - f (a • δ ^ i.val)) := by
  by_cases hz : a = 0
  · intro b c
    simp [hz]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hz)
  rw [mem_lattice, term_order F E hdeg hres m β hβ a i n hn.symm, WithTop.coe_le_coe] at ha
  have hs : InIwahoriPower F (3*n) (algebraMap F (Mat F) a) := by
    rw [← e.commutes, he, mem_lattice, ord_algebraMap, ramification_three F E hdeg hres,
      ← hn, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe]
    norm_num
  have hp := powers_close F E D e f he hf m β δ hβ hδ l hsub i
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, e.commutes, f.commutes,
    map_pow, map_pow, ← mul_sub]
  exact inIwahoriPower_antitone F (by omega) (IwahoriTraceDual.mul_mem F hs hp)

include hdeg hres he hf hprime hβ hδ hl hsub in
/-- Evaluation of the same three coefficients transfers the field layer and
agrees as a matrix up to the relative precision of the parameters. -/
theorem transfer_sum (a : Fin 3 → F) (r : ℤ) (hx : (∑ i, a i • β ^ i.val) ∈ lattice E r) :
    (∑ i, a i • δ ^ i.val) ∈ lattice D r ∧
      InIwahoriPower F (l+r) (e (∑ i, a i • β ^ i.val) - f (∑ i, a i • δ ^ i.val)) := by
  have ht (i : Fin 3) := term_close F E D hdeg hres e f he hf m β δ hβ hδ l hsub
    (a i) i r (terms_mem F E hdeg hres m hprime β hβ a r hx i)
  have hdiff : InIwahoriPower F (l+r)
      (e (∑ i, a i • β ^ i.val) - f (∑ i, a i • δ ^ i.val)) := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
    exact IwahoriUnits.add_mem F (IwahoriUnits.add_mem F (ht 0) (ht 1)) (ht 2)
  refine ⟨(hf _ _).mp ?_, hdiff⟩
  simpa only [sub_sub_cancel] using IwahoriUnits.sub_mem F ((he r _).mpr hx)
    (inIwahoriPower_antitone F (show r ≤ l+r by omega) hdiff)

include hdeg hres he hf hprime hβ hδ hl hsub in
/-- Every element in the source field layer has a matching target element. -/
theorem transfer (r : ℤ) (x : E) (hx : x ∈ lattice E r) :
    ∃ y : D, y ∈ lattice D r ∧ InIwahoriPower F (l+r) (e x - f y) := by
  obtain ⟨a, rfl⟩ := exists_expansion F E hdeg hres m hprime β hβ x
  exact ⟨_, transfer_sum F E D hdeg hres e f he hf m hprime β δ hβ hδ l hl hsub a r hx⟩

include hdeg hres he hf hprime hβ hδ hl hsub in
/-- Positive precision also preserves the exact order, in particular for
a uniformizer of the source field. -/
theorem transfer_order (r : ℤ) (x : E) (hx : ord E x = (r : WithTop ℤ)) :
    ∃ y : D, ord D y = (r : WithTop ℤ) ∧ InIwahoriPower F (l+r) (e x - f y) := by
  obtain ⟨y, hy, hclose⟩ := transfer F E D hdeg hres e f he hf m hprime β δ hβ hδ l hl hsub
    r x ((mem_lattice E).mpr hx.ge)
  refine ⟨y, ?_, hclose⟩
  symm
  apply ((mem_lattice D).mp hy).eq_or_lt.resolve_right
  intro hlt
  have hy' : y ∈ lattice D (r+1) := by
    rw [mem_lattice]
    by_cases htop : ord D y = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hn, WithTop.coe_lt_coe] at hlt
    rw [← hn, WithTop.coe_le_coe]
    omega
  have hx' := IwahoriUnits.add_mem F (inIwahoriPower_antitone F
    (show r+1 ≤ l+r by omega) hclose) ((hf _ _).mpr hy')
  rw [sub_add_cancel, he, mem_lattice, hx, WithTop.coe_le_coe] at hx'
  omega

end GL3LLC.StrictLayerTransfer
