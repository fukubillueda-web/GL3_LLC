import GL3LLC.LocalStandardChart

/-!
# A pole from the opposite Jacquet module

The statement obtained here applies to every irreducible quotient of
the normalized induction of a twisted Steinberg block and an unramified
line. In particular no identification of an exceptional quotient or
choice of a unitary normalization is needed.
-/

open LanglandsFirstMainLemma MeasureTheory Filter

namespace GL3LLC.Full.LocalStandard

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def lowerRelations (A : Irr F) : Submodule ℂ A.space :=
  Submodule.span ℂ {w | ∃ g : Group3 F,
    (∀ i j : Fin 3, ¬ (i = 2 ∧ j < 2) → g.val i j = (1 : Mat F) i j) ∧
    ∃ v, w = A.rep g v - v}

abbrev Lower (A : Irr F) := A.space ⧸ lowerRelations A

def project (A : Irr F) : A.space →ₗ[ℂ] Lower A := (lowerRelations A).mkQ

/-- Waldspurger (2003), §I.3, p. 243, and Corollary I.4.2, p. 245.
Frobenius reciprocity and opposite Jacquet duality in normalized
coordinates. The normalized action on the left includes |t|⁻¹. -/
axiom opposite_embedding (A : Irr F) (χ η : ContinuousQuasiChar F)
    (h : IndQuotient upper21 (pair21 (stTwo χ) η) A.cls) :
    ∃ i : Steinberg.space F 2 →ₗ[ℂ] Lower A, Function.Injective i ∧
      ∀ w v, project A v = i w → ∀ t : Fˣ,
        (residueCard F : ℂ) ^ unitOrder F t • project A (A.rep (diagUnit t) v) =
          i ((η t : ℂ) • w)

/-- Waldspurger (2003), Theorem I.4.1, p. 245. Nondegeneracy
and the exact asymptotic formula along powers of a fixed contracting
element. The threshold may depend on the vector. -/
axiom casselman_pairing (A : Irr F) (v : A.space) (hv : project A v ≠ 0)
    (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ l : Module.Dual ℂ (Lower A), l (project A v) ≠ 0 ∧
      ∃ L : Module.Dual ℂ A.space, (∃ K : Subgroup (Group3 F),
        IsOpen (K : Set (Group3 F)) ∧ ∀ g ∈ K, ∀ w, L (A.rep g w) = L w) ∧
      ∀ w, ∀ᶠ k : ℕ in atTop, L (A.rep (diagUnit (π ^ k)) w) =
        l (project A (A.rep (diagUnit (π ^ k)) w))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagUnit_mul (t u : Fˣ) : diagUnit (t*u) = diagUnit t * diagUnit u := by
  apply Units.ext
  change diag ((t:F)*(u:F)) = diag (t:F) * diag (u:F)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_succ]

open Section17DeterminantDepth Section17IwahoriFixedVector in
private theorem fixed_diag (A : Irr F) (v : A.space) :
    ∃ a, ∀ u ∈ unitFiltration F a, A.rep (diagUnit u) v = v := by
  obtain ⟨a,ha,hv⟩ := A.smooth v
  obtain _|a := a
  · omega
  refine ⟨a+1,fun u hu => ?_⟩
  have ht := (mem_unitFiltration_succ_iff_sub_mem_lattice F _ u).mp hu
  have hX : HasEntryDepth F (a+1 : ℕ) (diag (u:F) - 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diag]
    exact ht
  have he : diagUnit u = oneAddGL F ha _ hX := by
    apply Units.ext
    rw [coe_oneAddGL]
    change diag (u:F) = 1 + (diag (u:F) - 1)
    abel
  exact he ▸ hv _ hX

/-- A finite unit orbit makes the threshold uniform. This avoids any
assumption on the value of a matrix coefficient at units. -/
private theorem uniform_lifts (A : Irr F) (v : A.space) (hv : project A v ≠ 0)
    (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ l : Module.Dual ℂ (Lower A), l (project A v) ≠ 0 ∧
      ∃ f : Group3 F → ℂ, IsCoefficient F A.rep f ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∀ t : Fˣ, ord F (t:F) = ↑(k : ℤ) →
          f (diagUnit t) = l (project A (A.rep (diagUnit t) v)) := by
  obtain ⟨l,hl,L,hL,he⟩ := casselman_pairing A v hv π hπ
  obtain ⟨a,ha⟩ := fixed_diag A v
  let Q := UnitFiltrationQuotient F 0 a (Nat.zero_le a)
  let r (q : Q) := (unitFiltrationQuotientMk_surjective F (Nat.zero_le a) q).choose
  have ht := eventually_all.mpr (fun q : Q => he (A.rep (diagUnit (r q).val) v))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  refine ⟨l,hl,(fun g => L (A.rep g v)),⟨v,L,fun _ => rfl,hL⟩,N,fun k hk t ht => ?_⟩
  have hu : t / π ^ k ∈ unitFiltration F 0 := by
    rw [mem_unitFiltration_zero,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
      ord_div,ht,ord_pow,hπ,← WithTop.coe_one,← WithTop.coe_nsmul,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    simp
  let u : unitFiltration F 0 := ⟨_,hu⟩
  let q : Q := unitFiltrationQuotientMk F (Nat.zero_le a) u
  have hd : u.val / (r q).val ∈ unitFiltration F a :=
    (unitFiltrationQuotientMk_eq_mk_iff F (Nat.zero_le a) u (r q)).mp
      (unitFiltrationQuotientMk_surjective F (Nat.zero_le a) q).choose_spec.symm
  have ht' : A.rep (diagUnit t) v = A.rep (diagUnit (π^k)) (A.rep (diagUnit (r q).val) v) := by
    have hh : t = π^k * (r q).val * (u.val / (r q).val) := by
      change t = π^k * (r q).val * (t / π^k / (r q).val)
      rw [mul_assoc,mul_comm (r q).val,div_mul_cancel,mul_comm,div_mul_cancel]
    rw [hh,diagUnit_mul,diagUnit_mul,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,ha _ hd]
  dsimp only
  rw [ht']
  exact hN k hk q

theorem eventual_coefficient (A : Irr F) (χ η : ContinuousQuasiChar F)
    (h : IndQuotient upper21 (pair21 (stTwo χ) η) A.cls) (hu : Unram η)
    (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ (f : Group3 F → ℂ) (c : ℂ) (N : ℕ), IsCoefficient F A.rep f ∧ c ≠ 0 ∧
      ∀ k : ℕ, N ≤ k → ∀ t : Fˣ, ord F (t : F) = ↑(k : ℤ) →
        f (diagUnit t) = c * ((η π : ℂ) * (residueCard F : ℂ)⁻¹) ^ k := by
  obtain ⟨i,hi,he⟩ := opposite_embedding A χ η h
  letI := PlaneEigenvector.nontrivial_of_irreducible _ (steinberg_irreducible F 2 (by decide))
  obtain ⟨w,hw⟩ := exists_ne (0 : Steinberg.space F 2)
  obtain ⟨v,hv⟩ := Submodule.mkQ_surjective (lowerRelations A) (i w)
  change project A v = i w at hv
  have hne : project A v ≠ 0 := hv ▸ (show i w ≠ 0 from
    fun e => hw (hi (e.trans (map_zero _).symm)))
  obtain ⟨l,hl,f,hf,N,hN⟩ := uniform_lifts A _ hne π hπ
  refine ⟨f,_,N,hf,hl,fun k hk t ht => ?_⟩
  have ho : unitOrder F t = k := WithTop.coe_injective
    ((ord_coe_eq_unitOrder F t).symm.trans ht)
  have eq := he w v hv t
  rw [map_smul,← hv,ho,zpow_natCast,unram_pow η hu π hπ k t ht] at eq
  have eq' := congrArg l eq
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq'
  rw [hN k hk t ht,mul_pow,inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero k (residue_ne_zero F))
  rw [eq']
  field_simp [residue_ne_zero F]

def annulus (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (k : ℕ) : Set F := {t | ord F t = ↑(k : ℤ)}

open scoped Classical in
def slice (f : Group3 F → ℂ) (k : ℕ) (p : Base F) (z : F) : ℂ :=
  if z ∈ lattice F 0 ∧ ord F (block p z).det = ↑(k : ℤ) then evalMat f (block p z) else 0

/-- Godement–Jacquet Theorem 3.3, in additive matrix coordinates with
test the product of eight coordinate balls and the integer ring in the
ninth coordinate. No constancy on the box or on a determinant shell
is assumed. The multiplicative density gives q^(3k)
and the standard shift contributes q^(-k). Additive measure on the last
coordinate is normalized by vol(Oˣ)=1. -/
axiom rectangle_test [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (Base F)] [BorelSpace (Base F)]
    (ν : Measure (Base F)) [ν.IsAddHaarMeasure] (A : Irr F)
    (f : Group3 F → ℂ) (hf : IsCoefficient F A.rep f)
    (ψ : LocalAddCharData F) (s : ℂ) :
    ∃ μ : Measure F, μ.IsAddHaarMeasure ∧
      (∀ k, MeasurableSet (annulus F k) ∧
        (μ.real (annulus F k) : ℂ) = ((residueCard F : ℂ)⁻¹) ^ k) ∧
      ∀ d : Fin 8 → ℤ, InZetaIdeal (datum A.rep ψ s).roots (fun k =>
        ((residueCard F : ℂ)^3)^k * ((residueCard F : ℂ)⁻¹)^k *
          (∫ p in box F d, (∫ z, slice f k p z ∂μ) ∂ν))

theorem slice_translate (f : Group3 F → ℂ) (p : Base F)
    (hm : ord F (minor p) = 0) (hz : shift p ∈ lattice F 0)
    (k : ℕ) (v : ℂ)
    (hf : ∀ t : Fˣ, ord F (t : F) = ↑(k : ℤ) →
      evalMat f (block p ((t:F)+shift p)) = v) :
    (fun t => slice f k p (t + shift p)) = (annulus F k).indicator (fun _ => v) := by
  classical
  funext t
  have hg : ord F (block p (t+shift p)).det = ord F t := by
    rw [block_det _ ((ord_ne_top_iff F).mp (by rw [hm];simp)),ord_mul,hm,zero_add]
  by_cases ht : ord F t = ↑(k : ℤ)
  · have hu : t ∈ lattice F 0 := by rw [mem_lattice,ht]; exact_mod_cast Nat.zero_le k
    have hne := (ord_ne_top_iff F).mp (by rw [ht];simp)
    rw [slice,if_pos ⟨add_mem hu hz,hg.trans ht⟩,
      Set.indicator_of_mem (show t ∈ annulus F k from ht)]
    exact hf (Units.mk0 t hne) ht
  · rw [slice,if_neg (fun h => ht (hg.symm.trans h.2)),
      Set.indicator_of_notMem (show t ∉ annulus F k from ht)]

theorem quotient_pole (A : Irr F) (χ η : ContinuousQuasiChar F)
    (h : IndQuotient upper21 (pair21 (stTwo χ) η) A.cls) (hu : Unram η)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    (η π : ℂ) ∈ (datum A.rep ψ s).roots := by
  letI : MeasurableSpace F := _root_.borel F
  letI : BorelSpace F := ⟨rfl⟩
  obtain ⟨f,c,N,hf,hc,hN⟩ := eventual_coefficient A χ η h hu π hπ
  obtain ⟨d,hd⟩ := box_invariance A hf
  letI : MeasurableSpace (Base F) := _root_.borel _
  letI : BorelSpace (Base F) := ⟨rfl⟩
  let ν : Measure (Base F) := Measure.addHaar
  have ho : IsOpen (box F d) := by
    simp only [box,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (lattice_isOpen F _).preimage (continuous_apply i)
  have hcomp : IsCompact (box F d) :=
    isCompact_pi_infinite fun i => GeneralIwahori.isCompact_lattice F (d i)
  have hn : (ν.real (box F d) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [Measure.real_def,ENNReal.toReal_ne_zero]
    exact ⟨(ho.measure_pos ν ⟨0,fun _ => zero_mem _⟩).ne',hcomp.measure_ne_top⟩
  obtain ⟨μ,hμ,hm,hZ⟩ := rectangle_test ν A f hf ψ s
  letI := hμ
  let q := (residueCard F : ℂ)
  let v : Series := fun k => (q⁻¹)^k * (c * ((η π : ℂ) * q⁻¹)^k)
  have hv : ∀ᶠ k in atTop, ∀ p ∈ box F d, (∫ z, slice f k p z ∂μ) = v k := by
    filter_upwards [eventually_ge_atTop N] with k hk
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hd _ hp
    have he := slice_translate f p h₁ h₂ k _
      (fun t ht => (h₃ t).trans (hN k hk t ht))
    rw [← integral_add_right_eq_self (slice f k p) (shift p),he,
      integral_indicator_const _ (hm k).1,Complex.real_smul,(hm k).2]
  apply geometric_tail_pole (hZ d) (η π).ne_zero (mul_ne_zero hn hc)
  filter_upwards [hv] with k hk
  rw [setIntegral_congr_fun ho.measurableSet (g := fun _ => v k) hk,
    setIntegral_const,Complex.real_smul]
  have hq : q ≠ 0 := residue_ne_zero F
  change (q^3)^k * (q⁻¹)^k * ((ν.real (box F d) : ℂ) *
    (q⁻¹ ^ k * (c * ((η π : ℂ) * q⁻¹)^k))) = _
  rw [mul_pow,inv_pow,← pow_mul,Nat.mul_comm,pow_mul]
  field_simp

end
end GL3LLC.Full.LocalStandard

