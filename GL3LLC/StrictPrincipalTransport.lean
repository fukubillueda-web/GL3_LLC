import GL3LLC.CubicResidueData
import GL3LLC.IwahoriFourier

/-!
# Transport of principal-unit characters through a common precision

For close matrix realizations of two principal units, divide on each
side by the factor with the leading residue of the first unit. The
congruence survives division and forces the second quotient into the
next layer as well. Thus agreement on the individual factors gives
agreement on every pair of close units.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictPrincipalTransport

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
  (p : E) (q : D) (hp : (ValuativeRel.valuation E).IsUniformizer p)
  (hq : (ValuativeRel.valuation D).IsUniformizer q)

include hp in
private theorem power_order (r : ℕ) : ord E (p ^ r) = ((r : ℤ) : WithTop ℤ) := by
  rw [ord_pow, ord_uniformizer E hp]
  simp

include hdeg hres hp in
private theorem leading_digit (r : ℕ) (hr : 0 < r) (u : Eˣ) (hu : u ∈ unitFiltration E r) :
    ∃ z : ResidueField F, (u : E) - (1 + algebraMap F E (teichmuller F z : F) * p^r) ∈
      lattice E ((r : ℤ) + 1) := by
  have hx : (u : E) - 1 ∈ lattice E (r : ℤ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact (mem_unitFiltration_succ_iff_sub_mem_lattice E s u).mp hu
  have hpr := power_order E p hp r
  have hp0 := (ord_ne_top_iff E).mp (hpr ▸ WithTop.coe_ne_top (a := (r : ℤ)))
  have hx' : ((u : E) - 1) / p^r ∈ lattice E 0 := by
    rw [div_mem_lattice_iff E _ _ (r : ℤ) 0 hpr, add_zero]
    exact hx
  let a : ringOfIntegers E := ⟨_, (mem_lattice_zero_iff E).mp hx'⟩
  let z := (commonResidue F E hdeg hres).symm (residueMap E a)
  let b := teichmuller F z
  have hz : residueMap E a = extensionResidueMap F E (residueMap F b) := by
    rw [residueMap_teichmuller, ← commonResidue_apply F E hdeg hres]
    exact ((commonResidue F E hdeg hres).apply_symm_apply _).symm
  have hd : (a : E) - algebraMap F E (b : F) ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E a
      (algebraMap (ringOfIntegers F) (ringOfIntegers E) b)).mp
    exact hz.trans (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) b)
  have hm := mul_mem_lattice E ((mem_lattice E).mpr hpr.ge) hd
  have ha : p^r * (a : E) = (u : E) - 1 := mul_div_cancel₀ _ hp0
  rw [mul_sub, ha, mul_comm (p^r), ← sub_add_eq_sub_sub] at hm
  exact ⟨z, hm⟩

include hp in
private theorem factor (r : ℕ) (hr : 0 < r) (b : E) (hb : b ∈ lattice E 0) :
    ∃ t : Eˣ, t ∈ unitFiltration E r ∧ (t : E) = 1 + b*p^r := by
  have hpr := (mem_lattice E).mpr (power_order E p hp r).ge
  have hm := mul_mem_lattice E hb hpr
  rw [zero_add] at hm
  let t := positiveUnitOfLattice E hr ⟨_, hm⟩
  exact ⟨t.val, t.property, coe_positiveUnitOfLattice E hr _⟩

private theorem integral_unit (u : Eˣ) (hu : u ∈ unitGroup E) : (u : E) ∈ lattice E 0 := by
  rw [mem_lattice, (mem_unitGroup_iff_ord_eq_zero E u).mp hu]
  exact le_rfl

omit [ValuativeExtension F E] [Module.Finite F E] in
include he hf in
/-- Division by integral units preserves the common matrix congruence. -/
private theorem div_close (d : ℤ) (u t : Eˣ) (v s : Dˣ)
    (ht : t ∈ unitGroup E) (hv : v ∈ unitGroup D) (hs : s ∈ unitGroup D)
    (huv : InIwahoriPower F d (e (u : E) - f (v : D)))
    (hts : InIwahoriPower F d (e (t : E) - f (s : D))) :
    InIwahoriPower F d (e ((u/t : Eˣ) : E) - f ((v/s : Dˣ) : D)) := by
  have hti := (he 0 _).mpr (integral_unit E t⁻¹ ((unitGroup E).inv_mem ht))
  have hvs := (hf 0 _).mpr (integral_unit D (v/s) ((unitGroup D).div_mem hv hs))
  have hprod := IwahoriTraceDual.mul_mem F hts hvs
  rw [add_zero] at hprod
  have hm := IwahoriTraceDual.mul_mem F hti (IwahoriUnits.sub_mem F huv hprod)
  have h₁ : (s : D) * ((v/s : Dˣ) : D) = (v : D) := by
    rw [Units.val_div_eq_div_val, mul_div_cancel₀ _ (Units.ne_zero s)]
  have h₂ : ((t⁻¹ : Eˣ) : E) * (u : E) = ((u/t : Eˣ) : E) := by
    rw [Units.val_div_eq_div_val, Units.val_inv_eq_inv_val, div_eq_inv_mul]
  rw [zero_add, sub_mul, ← map_mul f (s : D), h₁, sub_sub_sub_cancel_right, mul_sub,
    ← map_mul, h₂, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hm
  exact hm

omit [ValuativeExtension F E] [Module.Finite F E] in
include he hf in
private theorem deeper (r n : ℕ) (hr : r ≤ n) (u : Eˣ) (v : Dˣ)
    (hu : u ∈ unitFiltration E (r+1))
    (hclose : InIwahoriPower F ((n : ℤ)+1) (e (u : E) - f (v : D))) :
    v ∈ unitFiltration D (r+1) := by
  rw [mem_unitFiltration_succ_iff_sub_mem_lattice, ← hf, map_sub, map_one]
  have hu' := (he _ _).mpr ((mem_unitFiltration_succ_iff_sub_mem_lattice E r u).mp hu)
  rw [map_sub, map_one] at hu'
  simpa only [sub_sub_sub_cancel_left] using IwahoriUnits.sub_mem F hu'
    (inIwahoriPower_antitone F (show ((r+1 : ℕ) : ℤ) ≤ (n : ℤ)+1 by omega) hclose)

include hdeg hres he hf hp hq in
/-- Agreement on each Teichmüller factor implies agreement on all principal
units whose multiplication matrices coincide to the required precision. -/
theorem transport (n j : ℕ) (hj : 0 < j)
    (hpow : ∀ r : ℕ, j ≤ r → InIwahoriPower F ((n : ℤ)+1) (e (p^r) - f (q^r)))
    (k : ContinuousQuasiChar E) (l : ContinuousQuasiChar D)
    (hk : ∀ u ∈ unitFiltration E (n+1), k u = 1)
    (hl : ∀ v ∈ unitFiltration D (n+1), l v = 1)
    (hagree : ∀ r : ℕ, j ≤ r → r ≤ n → ∀ z : ResidueField F, ∀ u : Eˣ, ∀ v : Dˣ,
      (u : E) = 1 + algebraMap F E (teichmuller F z : F) * p^r →
      (v : D) = 1 + algebraMap F D (teichmuller F z : F) * q^r → k u = l v) :
    ∀ u : Eˣ, ∀ v : Dˣ, u ∈ unitFiltration E j → v ∈ unitFiltration D j →
      InIwahoriPower F ((n : ℤ)+1) (e (u : E) - f (v : D)) → k u = l v := by
  let P (r : ℕ) := ∀ u : Eˣ, ∀ v : Dˣ, u ∈ unitFiltration E r → v ∈ unitFiltration D r →
    InIwahoriPower F ((n : ℤ)+1) (e (u : E) - f (v : D)) → k u = l v
  have hbase (r : ℕ) (hr : n+1 ≤ r) : P r := by
    intro u v hu hv _
    rw [hk u (unitFiltration_antitone E hr hu), hl v (unitFiltration_antitone D hr hv)]
  by_cases hcut : n+1 ≤ j
  · exact hbase j hcut
  refine Nat.decreasingInduction' (P := P) ?_ (show j ≤ n+1 by omega) (hbase _ le_rfl)
  intro r hr hjr ih u v hu hv huv
  have hr0 : 0 < r := hj.trans_le hjr
  obtain ⟨z, hz⟩ := leading_digit F E hdeg hres p hp r hr0 u hu
  let a := teichmuller F z
  have ha : algebraMap F E (a : F) ∈ lattice E 0 :=
    (mem_lattice_zero_iff E).mpr ((algebraMap (ringOfIntegers F) (ringOfIntegers E) a).property)
  have hA := (he _ _).mpr ha
  rw [e.commutes] at hA
  have hb : algebraMap F D (a : F) ∈ lattice D 0 := by
    rw [← hf, f.commutes]
    exact hA
  obtain ⟨t, ht, ht'⟩ := factor E p hp r hr0 _ ha
  obtain ⟨s, hs, hs'⟩ := factor D q hq r hr0 _ hb
  have hts : InIwahoriPower F ((n : ℤ)+1) (e (t : E) - f (s : D)) := by
    rw [ht', hs', map_add, map_add, map_one, map_one, add_sub_add_left_eq_sub, map_mul,
      map_mul, e.commutes, f.commutes, ← mul_sub]
    simpa only [zero_add] using IwahoriTraceDual.mul_mem F hA (hpow r hjr)
  have hdiv := div_close F E D e f he hf _ u t v s (unitFiltration_le_unitGroup E r ht)
    (unitFiltration_le_unitGroup D r hv) (unitFiltration_le_unitGroup D r hs) huv hts
  have hut : u/t ∈ unitFiltration E (r+1) := by
    apply (div_mem_unitFiltration_iff_congruentAtDepth E _ _ _
      (unitFiltration_le_unitGroup E r hu) (unitFiltration_le_unitGroup E r ht)).mpr
    change (u : E) - (t : E) ∈ lattice E ((r+1 : ℕ) : ℤ)
    rw [ht', Nat.cast_add, Nat.cast_one]
    exact hz
  have hvs := deeper F E D e f he hf r n (by omega) _ _ hut hdiv
  have heq := ih _ _ hut hvs hdiv
  rw [map_div, map_div, hagree r hjr (by omega) z t s ht' hs'] at heq
  exact div_left_injective heq

end GL3LLC.StrictPrincipalTransport
