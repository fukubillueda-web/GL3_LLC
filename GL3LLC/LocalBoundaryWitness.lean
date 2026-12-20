import GL3LLC.LocalThree

/-!
# Fixed witnesses in the boundary construction

At lines 3760–3835 the first companion is specified by three columns
in the parameter basis. All congruences below use the chain coordinates
of the original simple character. The normalized old uniformizer is
chosen independently of those coordinates. At line 4450 the root and
the output of the normalized construction can both be fixed in advance.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open CubicResidueData CubicTwistResidue AutomorphicCubic ResidualCharThree
open ArtinTraceCharacter GL3LLC.DirectCheck

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

noncomputable abbrev chainMatrix :=
  LinearMap.toMatrixAlgEquiv (basis F A.E A.degree A.res A.pi A.uniformizer)

/-- The three columns of γ₁ in the specified order 1, β, β². -/
def IsCompanion (N s : F) (X : Mat F) : Prop :=
  let L := A.chainMatrix.symm X
  L 1 = A.β ∧ L A.β = A.β^2 ∧ L (A.β^2) = algebraMap F A.E N - algebraMap F A.E s * A.β

variable (hp : ¬ 3 ∣ m)

include hp in
private theorem powers :
    ∃ b : Module.Basis (Fin 3) F A.E, b 0 = 1 ∧ b 1 = A.β ∧ b 2 = A.β^2 ∧
      ∀ i, b i = A.β ^ i.val := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral A.β)
    (CubicMinimalGenerator.adjoin_eq_top F A.E A.degree A.res m hp A.β A.order)
  let b := p.basis.reindex (finCongr (p.finrank.symm.trans A.degree))
  have hb (i : Fin 3) : b i = A.β ^ i.val := by
    unfold b
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  exact ⟨b, by simp [hb], by simp [hb], by simp [hb], hb⟩

include hp in
theorem companion_unique (N s : F) : ∃! X, A.IsCompanion N s X := by
  obtain ⟨b,h0,h1,h2,_⟩ := A.powers hp
  let L := b.constr F ![A.β, A.β^2, algebraMap F A.E N - algebraMap F A.E s * A.β]
  have hc : A.IsCompanion N s (A.chainMatrix L) := by
    unfold IsCompanion
    rw [AlgEquiv.symm_apply_apply]
    have h (i : Fin 3) : L (b i) =
        ![A.β, A.β^2, algebraMap F A.E N - algebraMap F A.E s * A.β] i :=
      b.constr_basis F _ _
    exact ⟨(congrArg L h0.symm).trans (h 0), (congrArg L h1.symm).trans (h 1),
      (congrArg L h2.symm).trans (h 2)⟩
  refine ⟨_,hc,?_⟩
  intro X hX
  apply A.chainMatrix.symm.injective
  apply b.ext
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [h0]; exact hX.1.trans hc.1.symm
  · rw [h1]; exact hX.2.1.trans hc.2.1.symm
  · rw [h2]; exact hX.2.2.trans hc.2.2.symm

variable (h : ℕ) (hm : m = 2*h) (N s₀ s₁ : F) (hA : A.Depressed N s₀)
  (hs₀ : s₀ = 0 ∨ ord F s₀ = ((-(h:ℤ)):WithTop ℤ))
  (hs₁ : ord F s₁ = ((-(h:ℤ)):WithTop ℤ))

include hp hm hA hs₀ hs₁ in
set_option maxHeartbeats 1000000 in
/-- The depth bound, polynomial and square-zero difference for the
prescribed companion, expressed in the original chain basis. -/
theorem companion_properties (X : Mat F) (hx : A.IsCompanion N s₁ X) :
    InIwahoriPower F (-(h:ℤ)) (X - A.matrix) ∧
    X^3 + algebraMap F (Mat F) s₁ * X = algebraMap F (Mat F) N ∧
    (X - A.matrix)^2 = 0 := by
  obtain ⟨b,h0,h1,h2,hb⟩ := A.powers hp
  let L := A.chainMatrix.symm X
  let C : Module.End F A.E := L - Algebra.lmul F A.E A.β
  have hL0 : L (b 0) = b 1 := by rw [h0,h1]; exact hx.1
  have hL1 : L (b 1) = b 2 := by rw [h1,h2]; exact hx.2.1
  have hL2 : L (b 2) = N • b 0 - s₁ • b 1 := by
    rw [h2,h0,h1,Algebra.smul_def,Algebra.smul_def,mul_one]
    exact hx.2.2
  have he (x : A.E) : C x = L x - A.β * x := rfl
  have hc0 : C (b 0) = 0 := by rw [he,hL0,h0,h1,mul_one,sub_self]
  have hc1 : C (b 1) = 0 := by rw [he,hL1,h1,h2,pow_two,sub_self]
  have hc2 : C (b 2) = (s₀-s₁) • b 1 := by
    rw [he,hL2,h0,h1,h2,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_sub]
    unfold Depressed at hA
    linear_combination -hA
  have hc (x : A.E) : C x = b.repr x 2 • C (b 2) := by
    have hu := congrArg C (b.sum_repr x).symm
    simpa only [map_add, map_smul, Fin.sum_univ_three, hc0, hc1, smul_zero, zero_add] using hu
  have hmat : X - A.matrix = A.chainMatrix C := by
    rw [show C = L - Algebra.lmul F A.E A.β from rfl, map_sub,
      show A.chainMatrix L = X from A.chainMatrix.apply_symm_apply X]
    rfl
  refine ⟨?_,?_,?_⟩
  · have hs : s₀-s₁ ∈ lattice F (-(h:ℤ)) := by
      apply sub_mem_lattice F _ ((mem_lattice F).mpr hs₁.ge)
      rcases hs₀ with heq|ho
      · rw [heq]; exact zero_mem _
      · exact (mem_lattice F).mpr ho.ge
    let c := algebraMap F A.E (s₀-s₁) / A.β
    have hd : c ∈ lattice A.E (-(h:ℤ)) := by
      unfold c
      rw [div_mem_lattice_iff A.E _ _ (-(m:ℤ)) _ A.order,
        mem_lattice,ord_algebraMap,ramification_three F A.E A.degree A.res]
      have ht := nsmul_le_nsmul_right ((mem_lattice F).mp hs) 3
      rw [← WithTop.coe_nsmul,nsmul_eq_mul] at ht
      exact le_trans (WithTop.coe_le_coe.mpr (by omega)) ht
    have hβ : A.β ≠ 0 := (ord_ne_top_iff A.E).mp (by rw [A.order]; simp)
    have hlast : C (b 2) = A.β^2*c := by
      rw [hc2,h1,Algebra.smul_def]
      unfold c
      field_simp
    rw [hmat]
    intro i j
    let d := 2 - (j.val : ℤ)
    let x := basis F A.E A.degree A.res A.pi A.uniformizer j
    have hj : x ∈ lattice A.E d :=
      (mem_lattice A.E).mpr (ord_basis F A.E A.degree A.res A.pi A.uniformizer j).ge
    have hsum : (∑ i : Fin 3, b.repr x i • A.β ^ i.val) = x := by
      simpa only [hb] using b.sum_repr x
    have hl : b.repr x 2 • A.β^2 ∈ lattice A.E d :=
      StrictLayerTransfer.terms_mem F A.E A.degree A.res m hp A.β A.order
        (fun i => b.repr x i) d (hsum.symm ▸ hj) 2
    have hdepth : C x ∈ lattice A.E (-(h:ℤ)+d) := by
      rw [hc,hlast,← smul_mul_assoc,mul_comm]
      exact mul_mem_lattice A.E hd hl
    have hu := (mem_lattice_iff F A.E A.degree A.res A.pi A.uniformizer _ _).mp hdepth i
    rw [chainMatrix,LinearMap.toMatrixAlgEquiv_apply,
      show entryDepth (-(h:ℤ)) i j = (-(h:ℤ)+d+i.val)/3 by unfold d entryDepth; omega]
    exact hu
  · apply A.chainMatrix.symm.injective
    rw [map_add,map_pow,map_mul,AlgEquiv.commutes,AlgEquiv.commutes]
    apply b.ext
    intro i
    rw [show A.chainMatrix.symm X = L from rfl, show L^3 = L * (L*L) by rw [pow_succ', pow_two]]
    change L (L (L (b i))) + s₁ • L (b i) = N • b i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp only [hL0,hL1,hL2,map_sub,map_smul,sub_add_cancel]
  · have hz : C^2 = 0 := by
      rw [pow_two]
      ext x
      change C (C x) = 0
      rw [hc x,hc2,map_smul,map_smul,hc1,smul_zero,smul_zero]
    rw [hmat,← map_pow,hz,map_zero]

variable [CharZero F] [CharP (ResidueField F) 3]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (p : ringOfIntegers A.E) (hu : (ValuativeRel.valuation A.E).IsUniformizer (p:A.E))
  (a : ResidueField F) (ha : a ≠ 0)
  (hn : A.β * (p:A.E)^m = algebraMap F A.E (teichmuller F a:F))

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hp hu in
/-- An old normalization exists before choosing a root or a companion.
Starting at any uniformizer p, the new one has the same first digit. -/
theorem old_normalization :
    ∃ (q : ringOfIntegers A.E) (z : ResidueField F),
      (ValuativeRel.valuation A.E).IsUniformizer (q:A.E) ∧ z ≠ 0 ∧
      (q:A.E) - (p:A.E) ∈ lattice A.E 2 ∧
      A.β * (q:A.E)^m = algebraMap F A.E (teichmuller F z:F) := by
  let u := leadingUnit A.E p hu m A.β A.order
  let j := commonResidue F A.E A.degree A.res
  let z := j.symm (residueMap A.E u)
  have hz : z ≠ 0 := (map_ne_zero_iff _ j.symm.injective).mpr
    (norm_digit_ne_zero p hu A.β A.order)
  have hc : A.β * (p:A.E)^m - algebraMap F A.E (teichmuller F z:F) ∈ lattice A.E 1 := by
    rw [A.teich_base p₃]
    apply (residueMap_eq_zero_iff A.E (u - teichmuller A.E (j z))).mp
    rw [map_sub,residueMap_teichmuller,show j z = residueMap A.E u from j.apply_symm_apply _,
      sub_self]
  obtain ⟨q,hq,hc',hq'⟩ := A.choose_uniformizer p₃ hp p hu z hz 1 (by omega) hc
  exact ⟨q,z,hq,hz,hc',hq'⟩

omit [CharZero F] [CharP (ResidueField F) 3] in
private theorem conjugate_embed (D : CubicParameter F m) (g t : Group3 F) (x : D.E) :
    g.val * D.embedAt t x * (g⁻¹).val = D.embedAt (g*t) x := by
  simp only [embedAt_apply,mul_inv_rev, Units.val_mul,mul_assoc]

include hp hm hA hs₀ hs₁ hψ he hlt hu ha hn in
set_option maxHeartbeats 1500000 in
/-- Lemma 14.4 with both choices prescribed. The old field may already
carry an unrelated uniformizer for its chain coordinates. Rebase it at
p for the transfer and conjugate the answer back to the original basis. -/
theorem boundary_prescribed (hs : A.IsSimple ψ) (X : Mat F) (hx : A.IsCompanion N s₁ X) :
    ∃ (D : CubicParameter F m) (g : Group3 F),
      A.SameAt D g ∧ D.IsSimple ψ ∧ D.HasDifferent h ∧ D.Normalized a ∧
      D.embedAt g D.β = X ∧ D.Depressed N s₁ ∧
      InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧
      (A.matrix * D.embedAt g D.β).trace = -(s₀+s₁) ∧
      InIwahoriPower F ((h:ℤ)+1) (D.embedAt g (D.pi:D.E) - A.embed (p:A.E)) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  obtain ⟨hc,hpoly,hsq⟩ := A.companion_properties hp h hm N s₀ s₁ hA hs₀ hs₁ X hx
  obtain ⟨w,_,hw⟩ := CubicWildDifferent.exists_w F A.E A.degree A.res p₃ A.pi A.uniformizer
  obtain ⟨D,g,hAD,hsD,_,hX⟩ :=
    ClassicalAdjustment.vary A ψ hψ p₃ hp (A.minimal hp) hs w hw h (by omega) _ hc
  rw [add_sub_cancel] at hX
  have hD := D.depressed_of_matrix g X hX N s₁ hpoly
  have hd := (Checked.CubicParameter.depressed_different D hp p₃ e he N s₁ hD
    (by omega)).2 h hm hs₁
  obtain ⟨k,hl,hk,hhk⟩ := A.basis_change p hu
  let B := A.rebase p hu k hhk
  have hAB : A.SameAt B k := (A.rebase_spec ψ p hu hs k hl hk hhk).1
  have hb : B.Normalized a := hn
  have hβ : k.val * B.matrix * (k⁻¹).val = A.matrix := hk A.β
  have hsub : InIwahoriPower F ((h:ℤ)-m) (B.matrix - D.embedAt (k⁻¹*g) D.β) := by
    rw [hl, mul_sub, sub_mul, hβ, conjugate_embed, mul_inv_cancel_left, hX,
      show (h:ℤ)-m = -(h:ℤ) by omega]
    simpa only [neg_sub] using IwahoriUnits.neg_mem F hc
  obtain ⟨E,t,hBE,hsE,hdE,hnE,heE,hq⟩ := B.normalize_change D ψ hψ p₃ hp (k⁻¹*g)
    (hAB.symm.trans hAD) a ha hb h (by omega) hsub hsD h hd
  have hEX : E.embedAt (k*t) E.β = X := by
    rw [← conjugate_embed,heE,conjugate_embed,mul_inv_cancel_left,hX]
  have hE := E.depressed_of_matrix _ _ hEX N s₁ hpoly
  rw [← hEX] at hc hsq
  refine ⟨E,k*t,hAB.trans hBE,hsE,hdE,hnE,hEX,hE,hc,
    A.boundary_cross_trace E hp N s₀ s₁ hA _ hE hsq,?_⟩
  have hp' : k.val * B.embed (B.pi : B.E) * (k⁻¹).val = A.embed (p:A.E) := hk p
  rw [hl,mul_sub,sub_mul,hp',conjugate_embed] at hq
  simpa only [neg_sub] using IwahoriUnits.neg_mem F hq

variable (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v₀ : ringOfIntegers F) (hv₀ : (v₀:F) = s₀ * (ϖ:F)^h)
  (y : ResidueField F)
  (hy : y^4 - residueMap F v₀*y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0)
  (had : A.IsAdapted ψ) (ξ : ContinuousQuasiChar A.E)
  (hξ : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ)

local notation "r₁" => (y^2 / residueMap F (leadingUnit F ϖ hϖ m N hN))
local notation "Ψ" => (absoluteTraceAddCharThreeUnits (ResidueField F) standardPsi0)
local notation "sY" => (liftSecond h ϖ y)

/-- The two lemmas use exactly one derivative digit, correction and
inducing field. Multiplicative conductor h+1 means Swan conductor h. -/
def InitialValues (D : CubicParameter F m) (hd : D.HasDifferent h)
    (κ : ContinuousQuasiChar D.E) : Prop :=
  (∃ t : ringOfIntegers F, (t:F) = sY^2 / N ∧ residueMap F t = r₁) ∧
  r₁ = a * D.derivativeDigit h hd ^ 2 ∧
  IsMultiplicativeConductor D.E κ (h+1) ∧
  (∀ t ∈ unitFiltration F 1, κ (D.scalarUnits t) = 1) ∧
  (∀ (z : ResidueField F) (u : D.Eˣ),
    (u:D.E) = 1 + algebraMap F D.E (teichmuller F z:F) * (D.pi:D.E)^h →
    κ u = Ψ (z / (a * D.derivativeDigit h hd ^ 3))) ∧
  κ (D.scalarUnits (LocalCorrectionCharacter.unitGroupUniformizerUnit F
    D.normPi D.normPi_uniformizer)) = Ψ ((h : ResidueField F) / r₁) ∧
  ξ A.paramUnit ^ 3 = ξ (A.scalarUnits A.normUnit) * Ψ (-r₁) ∧
  D.LinearProduct ψ h κ ∧ D.Corrected ψ κ h ∧ ¬ D.IsAdapted ψ ∧
  ∃ χ : ContinuousQuasiChar D.E, A.BoundaryValues D κ ξ (ξ A.paramUnit) χ ∧
    (∀ χ', A.BoundaryValues D κ ξ (ξ A.paramUnit) χ' → χ' = χ) ∧
    A.BoundaryInduction D ψ h ξ χ

include hp hm hA hs₀ hψ hψ₀ ha hv₀ hy had hξ in
set_option maxHeartbeats 2000000 in
/-- Lemma 14.5 for *any* previously chosen presentation of the given
companion and *any* correction in the prescribed normalization. -/
theorem boundary_initial_at (D : CubicParameter F m) (g : Group3 F) (hAD : A.SameAt D g)
    (hx : A.IsCompanion N sY (D.embedAt g D.β)) (hd : D.HasDifferent h)
    (hnD : D.Normalized a) (κ : ContinuousQuasiChar D.E) (hk : D.IsCorrection ψ hψ h a κ) :
    A.InitialValues h N ψ a hN ϖ hϖ y ξ D hd κ := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have hy' := BoundaryQuarticResidues.root_ne_zero (norm_digit_ne_zero ϖ hϖ N hN) hy
  have hs : ord F sY = ((-(h:ℤ)):WithTop ℤ) :=
    StationaryActualBetaOrder.teichmuller_uniformizer_zpow_order F h ϖ hϖ y hy'
  obtain ⟨hc,hpoly,hsq⟩ := A.companion_properties hp h hm N s₀ sY hA hs₀ hs _ hx
  have hD := D.depressed_of_matrix g _ rfl N sY hpoly
  have hmix := A.boundary_cross_trace D hp N s₀ sY hA g hD hsq
  have hcube := A.initial_cube ψ hψ₀ h hm hp N s₀ hA hs₀ hN ϖ hϖ v₀ hv₀ y hy had ξ hξ
  have hact := D.boundary_quartic_action h hm hp a ha hnD N sY hD hN ϖ hϖ y p₃ hh hd hs
    rfl (residueMap F v₀) hy
  have hl := A.boundary_linear D ψ hψ hψ₀ h hm hp g hAD had hc N s₀ sY hD hmix ϖ hϖ
    v₀ hv₀ y rfl hd a ha hnD κ hk hact
  obtain ⟨χ,hχ,huniq⟩ := A.initial_lift D ψ hψ h hm hp N s₀ hA hN ϖ hϖ y ξ hξ g hAD
    hD hs hd a κ hk hl hcube hψ₀
  obtain ⟨t,ht,hr,hr'⟩ := D.boundary_ratio_derivative h hm hp a ha hnD N sY hD hN ϖ hϖ
    y p₃ hh hd hs rfl
  have hk' := D.correction_conductor ψ hψ hψ₀ hp h hd (by omega) a ha κ hk
  rw [show 3*h-m=h by omega] at hk'
  refine ⟨⟨t,ht,hr⟩,hr.symm.trans hr',hk',D.correction_base_principal ψ hψ h hd (by omega) a κ hk,?_,
    D.boundary_norm_correction_value ψ hψ hψ₀ h hm hp hd a ha hnD κ hk N sY hD hs hN
      ϖ hϖ y rfl,hcube,hl,(D.boundary_corrected_iff ψ hψ h hm hp κ).mpr hl,
    D.corrected_not_adapted ψ h hm hp κ hk' hl,χ,hχ,huniq,
    A.boundary_values_weil D ψ hψ p₃ h hm hp hd κ ξ _ χ hl hχ⟩
  intro z u hu'
  rw [D.teich_base p₃] at hu'
  exact D.correction_top_integral ψ hψ hψ₀ h hm hp hd a ha κ hk
    (teichmuller D.E (D.resEquiv z)) z (residueMap_teichmuller _ _) u hu'

include hp hm hA hs₀ hψ hψ₀ he hlt hu ha hn hv₀ hy had hξ in
set_option maxHeartbeats 1500000 in
/-- Joint witness for Lemmas 14.4 and 14.5, relative to p, a and y.
The same matrix X and new uniformizer are retained in every assertion. -/
theorem boundary_witness (X : Mat F) (hx : A.IsCompanion N sY X) :
    (s₀ = 0 → QuasiCharTrivialOnUnitFiltration A.E ξ h) ∧
    (s₀ ≠ 0 → IsMultiplicativeConductor A.E ξ (h+1)) ∧
    ∃ (D : CubicParameter F m) (g : Group3 F) (hd : D.HasDifferent h)
        (κ : ContinuousQuasiChar D.E),
      A.SameAt D g ∧ D.IsSimple ψ ∧ D.Normalized a ∧ D.embedAt g D.β = X ∧
      D.Depressed N sY ∧ InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧
      (A.matrix * D.embedAt g D.β).trace = -(s₀+sY) ∧
      InIwahoriPower F ((h:ℤ)+1) (D.embedAt g (D.pi:D.E) - A.embed (p:A.E)) ∧
      D.IsCorrection ψ hψ h a κ ∧ A.InitialValues h N ψ a hN ϖ hϖ y ξ D hd κ := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => hp (by simp [hm,hz])
  have hy' := BoundaryQuarticResidues.root_ne_zero (norm_digit_ne_zero ϖ hϖ N hN) hy
  have hs := StationaryActualBetaOrder.teichmuller_uniformizer_zpow_order F h ϖ hϖ y hy'
  obtain ⟨_,hzero,hne⟩ := Checked.CubicParameter.boundary_original_conductor A ψ hψ h hm hp
    e he hlt N s₀ hA hs₀ had ξ hξ p₃
  obtain ⟨D,g,hAD,hsD,hd,hnD,hX,hD,hc,ht,hq⟩ :=
    A.boundary_prescribed hp h hm N s₀ sY hA hs₀ hs ψ hψ e he hlt p hu a ha hn had.1 X hx
  obtain ⟨κ,hk⟩ := D.exists_corrector_weak ψ hψ hψ₀ hp h hd (by omega) (by omega) a ha
  refine ⟨hzero,hne,D,g,hd,κ,hAD,hsD,hnD,hX,hD,hc,ht,hq,hk,?_⟩
  exact A.boundary_initial_at hp h hm N s₀ hA hs₀ ψ hψ hψ₀ a ha hN ϖ hϖ v₀ hv₀ y hy
    had ξ hξ D g hAD (hX.symm ▸ hx) hd hnD κ hk

end GL3LLC.CubicParameter

namespace GL3LLC.CubicParameter

open GodementJacquet AutomorphicCubic CubicResidueData CubicTwistResidue
open CubicWeil CubicComparison Section17Supercuspidal BoundaryConstruction
open CubicStationaryArithmetic Section17IwahoriPowers GL3LLC.DirectCheck

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  [AddCommGroup V] [Module ℂ V] (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (h b : ℕ) (hh : h = 2*b) (hm : m = 2*h) (hp : ¬ 3 ∣ m)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (h:ℤ) < 3*e)
  (N s : F) (heq : A.Depressed N s)
  (hs : s = 0 ∨ ord F s = ((-(h:ℤ)):WithTop ℤ))
  (hN : ord F N = ((-(m:ℤ)):WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ:F))
  (v : ringOfIntegers F) (hv : (v:F) = s * (ϖ:F)^h)
  (y : ResidueField F)
  (hy : y^4 - residueMap F v * y^3 + residueMap F (leadingUnit F ϖ hϖ m N hN)^2 = 0)
  (had : A.IsAdapted ψ) (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E) (hmodel : A.Model ψ ρ ξ)

/-- The field and character data retained at the end of §14. No
Galois, matching or self-twist conclusions enter this predicate. -/
def NormalizedAtRoot (D : CubicParameter F m) (χ : ContinuousQuasiChar D.E) : Prop :=
  ∃ (g : Group3 F) (a : ResidueField F) (κ : ContinuousQuasiChar D.E)
      (hd : D.HasDifferent h),
    A.SameAt D g ∧ InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧
    D.second - liftSecond h ϖ y ∈ lattice F (1-(h:ℤ)) ∧
    D.tr ∈ lattice F ((1-(h:ℤ)+2)/3) ∧ a ≠ 0 ∧ D.Normalized a ∧
    y^2 / residueMap F (leadingUnit F ϖ hϖ m N hN) = a * D.derivativeDigit h hd ^ 2 ∧
    D.IsCorrection ψ hψ h a κ ∧ D.Corrected ψ κ (jmin m h) ∧
    A.BoundaryValues D κ ξ (ξ A.paramUnit * ψ.character D.tr) χ

include hψ hψ₀ hm hp he hlt heq hs hv hy had hmodel in
theorem normalized_at_root :
    ∃ (D : CubicParameter F m) (χ : ContinuousQuasiChar D.E),
      A.NormalizedAtRoot ψ hψ h N hN ϖ hϖ y ξ D χ := by
  obtain ⟨D,t,a,κ,χ,hd,hAD,_,hc,hsec,_,ht,ha,hn,hr,hk,hcorr,hχ,_⟩ :=
    Checked.CubicParameter.boundary_normalized_character A ψ hψ hψ₀ h hm hp e he hlt
      N s heq hs hN ϖ hϖ v hv y hy had ξ hmodel.1
  exact ⟨D,χ,t,a,κ,hd,hAD,hc,hsec,ht,ha,hn,hr,hk,hcorr,hχ⟩

include hψ hψ₀ hh hm hp he hlt heq hy had hmodel in
set_option maxHeartbeats 1800000 in
/-- A split quartic with a square negative root. Both the output field
and the inducing character of the boundary construction are inputs. -/
theorem cyclic_at_root (hy0 : y ≠ 0) (hsq : IsSquare (-y))
    (hsplit : (boundaryQuartic (residueMap F v)
      (residueMap F (leadingUnit F ϖ hϖ m N hN))).Splits)
    (D : CubicParameter F m) (χ : ContinuousQuasiChar D.E)
    (hD : A.NormalizedAtRoot ψ hψ h N hN ϖ hϖ y ξ D χ) :
    ∃ _ : IsGalois F D.E,
      IsCyclic (D.E ≃ₐ[F] D.E) ∧ D.HasDifferent h ∧
      IsMultiplicativeConductor D.E χ (h+1) ∧
      Matches F A.E ψ m ξ ρ (LocalWeil.induced F D.E χ) ∧
      Nat.card (SelfTwist.X (LocalWeil.induced F D.E χ)) = 9 ∧
      ∀ g : D.E ≃ₐ[F] D.E, g ≠ 1 →
        ord D.E (g (D.pi : D.E) / (D.pi : D.E) - 1) = ((b:ℤ):WithTop ℤ) ∧
        CyclicCubicQuotient.quotient g (CyclicCubicQuotient.quotient g χ) = 1 := by
  obtain ⟨t,a,κ,hd,hAD,hc,hsec,ht,ha,hn,hr,hk,hcorr,hχ⟩ := hD
  have hl : D.LinearProduct ψ h κ := by
    apply (D.boundary_corrected_iff ψ hψ h hm hp κ).mp
    intro u hu hu'
    exact hcorr u (unitFiltration_antitone D.E (by unfold jmin; omega) hu) hu'
  have hind := A.boundary_values_weil D ψ hψ (ringChar.eq _ 3) h hm hp hd κ ξ _ χ hl hχ
  have hev : Even h := ⟨b, by omega⟩
  letI hgal := D.boundary_galois h hev hm hp e he hlt ht ϖ hϖ y hy0 hsq hsec
  have hcard : Nat.card (D.E ≃ₐ[F] D.E) = 3 :=
    (IsGalois.card_aut_eq_finrank F D.E).trans D.degree
  have hsplit' := fun g hg => A.boundary_cyclic_splitting D ψ hψ₀ h hm hp hd a hn
    ξ χ hind g hg _ _ y (norm_digit_ne_zero ϖ hϖ N hN) hy hr
  refine ⟨hgal,isCyclic_of_prime_card hcard,hd,hind.1,?_,?_,?_⟩
  · have hf := A.boundary_weil_formulas D ψ hψ hψ₀ h hm hp had.1 t hAD hc
      (A.depressed_trace hp N s heq) hd a ha hn ξ hmodel.1 κ χ hk hcorr hχ hind
    obtain ⟨_,I,η,hη,hi⟩ := hmodel
    have hm' : 0 < m := Nat.pos_of_ne_zero fun hz => hp (by simp [hz])
    have hρ := adapted_supercuspidal F A.E A.degree A.res A.pi A.uniformizer m hm' hp ψ hψ
      (ringChar.eq _ 3) A.β A.order ξ I η hη ρ hi
    have hodd : Odd (Module.finrank F D.E) := by rw [D.degree]; decide
    rw [← sigma_eq_induced_of_odd F D.E hodd χ]
    exact of_weil_formulas F A.E A.degree A.res A.pi A.uniformizer ψ hψ m hm' A.β A.order
      ξ I η hη ρ hi hρ (ringChar.eq _ 3) hp _ hf
  · letI := Fintype.ofFinite (D.E ≃ₐ[F] D.E)
    haveI : Nontrivial (D.E ≃ₐ[F] D.E) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [← Nat.card_eq_fintype_card,hcard]
      decide)
    obtain ⟨g, hg⟩ := exists_ne (1 : D.E ≃ₐ[F] D.E)
    exact (hsplit' g hg).2 hsplit
  · intro g hg
    obtain ⟨c,_,hc',ho⟩ := D.cyclic_break h hd g hg
    refine ⟨?_,(hsplit' g hg).1.mpr hsplit⟩
    rwa [show b = c by omega]

end GL3LLC.CubicParameter

namespace GL3LLC.BoundaryTameBase

open Polynomial LocalWeil GodementJacquet CubicComparison CubicResidueData CubicTwistResidue
open BoundaryOcticPlane BoundaryPrimedQuartic BoundaryTameSplittingCompletion2
open BoundaryProjectiveTwist BoundaryCharacterAction BoundaryResidueRootPlane
open BoundaryTraceNormalization BoundaryTameDescent ArtinTraceCharacter GL3LLC.DirectCheck

variable (F T : Type) [Field F] [Field T] [CharZero T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (ht : ¬ 3 ∣ Module.finrank F T)
  (m : ℕ) (hp : ¬ 3 ∣ m) (N s : F)
  (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (u : ringOfIntegers T) (hε : residueMap T u ^ 2 = 1)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ)) (hlt : (m:ℤ) < 6*e)
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1) (hφ₀ : NormalizedPsi T φ)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 T) V)
  (B : CubicParameter T (4*b)) (had : B.IsAdapted φ)
  (ξ : ContinuousQuasiChar B.E) (hmodel : B.Model φ ρ ξ)
  (hA : B.Depressed ((u:T)^3 * algebraMap F T N) ((u:T)^2 * algebraMap F T s))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)

local notation "H₀" => scale_order F T m b hb ϖ hϖ
local notation "S₀" => scaledS F T m N s hN hs ((ϖ:T)^b) H₀
local notation "B₀" => scaledB F T m N s hN hs ((ϖ:T)^b) H₀
local notation "eT" => ramificationIndex F T
local notation "ε" => (ramificationIndex F T : ResidueField T)
local notation "N₁" => ((u:T)^3 * algebraMap F T N)
local notation "s₁" => ((u:T)^2 * algebraMap F T s)
local notation "hn₁" => N_order F T m N hN b hb u hε
local notation "ι" => ZMod.castHom (dvd_refl 3) (ResidueField T)

/-- All conclusions are about the one indicated induction. Precomposition
on characters corresponds to the inverse field action on leading digits. -/
def TameConclusion (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E) : Prop :=
  ∃ hgal : IsGalois T D.E,
    letI : Algebra.IsSeparable T D.E := hgal.1
    let τ := induced T D.E χ
    IsCyclic (D.E ≃ₐ[T] D.E) ∧ D.HasDifferent (2*b) ∧
    IsMultiplicativeConductor D.E χ (2*b+1) ∧
    (∀ g : D.E ≃ₐ[T] D.E, g ≠ 1 →
      ord D.E (g (D.pi : D.E) / (D.pi : D.E) - 1) = ((b:ℤ):WithTop ℤ) ∧
      CyclicCubicQuotient.quotient g (CyclicCubicQuotient.quotient g χ) = 1) ∧
    Matches T B.E (traceAddCharData F T ψ) (4*b) ξ ρ τ ∧
    Nat.card (SelfTwist.X τ) = 9 ∧ selfTwists T τ = AutomorphicSelfTwist.X T ρ ∧
    Nat.card (AutomorphicSelfTwist.X T ρ) = 9 ∧
    BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ) S₀ B₀ ∧
    ∃ (hM : Matches T B.E φ (4*b) ξ ρ τ)
      (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)
      (C : SelfTwist.X τ ≃* Multiplicative (boundaryRootModule S₀ B₀))
      (P : SelfTwist.X τ → SelfTwist.X τ → ZMod 3),
      let R := relabel F T τ hM.2.1 hM.1 hx
      let J := selfTwistsEquiv T τ hM.2.1 hM.1
      (∀ x : SelfTwist.X τ, ∃ (c : T) (r : ringOfIntegers T), (r:T) = c * (ϖ:T)^b ∧
        (∀ t ∈ unitFiltration T (b/2+1), (J.symm x).val t =
          (traceAddCharData F T ψ).character (c * ((t:T)-1))) ∧
        residueMap T r = ε * (C x).toAdd.val) ∧
      (∀ x y, ι (P x y) = ε * boundaryRootPairing B₀ (ε * (C x).toAdd.val)
        (ε * (C y).toAdd.val)) ∧
      (∀ x, P x x = 0) ∧
      (∀ x y z, P (x*y) z = P x z + P y z) ∧ (∀ x y z, P x (y*z) = P x y + P x z) ∧
      (∀ x, (∀ y, P x y = 0) → x = 1) ∧
      (∀ g x, (C (R g x)).toAdd = planeAction F T m N s hN hs ((ϖ:T)^b) H₀ g.symm
        (C x).toAdd) ∧ ∀ g x y, P (R g x) (R g y) = P x y

variable (v : ringOfIntegers T) (hv : (v:T) = (u:T)^2 * algebraMap F T s * (ϖ:T)^(2*b))
  (y : ResidueField T)
  (hy : y^4 - residueMap T v * y^3 + residueMap T (leadingUnit T ϖ hϖ (4*b)
    ((u:T)^3 * algebraMap F T N) (N_order F T m N hN b hb u hε))^2 = 0)

omit [IsGalois F T] [CharP (ResidueField F) 3]
  [IsSplittingField F T (integralBoundaryOctic s N)] in
include ht hp hs hε he hlt hφ hφ₀ had hmodel hA hv hy in
set_option maxHeartbeats 1500000 in
theorem normalized_primed_root :
    ∃ (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E),
      B.NormalizedAtRoot φ hφ (2*b) N₁ hn₁ ϖ hϖ y ξ D χ := by
  have hp' : ¬ 3 ∣ 4*b := hb ▸ CubicParameter.pullback_prime T ht hp
  obtain ⟨he',hlt'⟩ := upper_bound F T m b hb e he hlt
  exact B.normalized_at_root φ hφ hφ₀ (2*b) (by omega) hp' _ he' (by simpa using hlt')
    N₁ s₁ hA (s_order F T m s hs b hb u hε) hn₁ ϖ hϖ v hv y hy had ρ ξ hmodel

include ht hp hs hε he hlt hφ hφ₀ had hmodel hA hψ hv hy in
set_option maxHeartbeats 3300000 in
set_option maxRecDepth 3500 in
/-- Proposition 15.7 for any specified primed root and any field and
character retained by the construction for that root. The shifted
identity for a norm pullback is CubicParameter.shifted_pullback. -/
theorem cyclic_twists_at
    (hsc : ∀ x : T, φ.character x = (traceAddCharData F T ψ).character ((eT:T)⁻¹*x))
    (hu : (u:T) = (eT:T))
    (hξ : ∀ (g : T ≃ₐ[F] T) (x y : B.Eˣ) (c : T),
      (x:B.E) = B.β + algebraMap T B.E c →
      (y:B.E) = B.β + algebraMap T B.E (g.symm c) → ξ y = ξ x)
    (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E)
    (hD : B.NormalizedAtRoot φ hφ (2*b) N₁ hn₁ ϖ hϖ y ξ D χ) :
    TameConclusion F T m N s hN hs b hb ϖ hϖ φ ρ B ξ ψ D χ := by
  have hp' : ¬ 3 ∣ 4*b := hb ▸ CubicParameter.pullback_prime T ht hp
  obtain ⟨he',hlt'⟩ := upper_bound F T m b hb e he hlt
  obtain ⟨hy0,hsq⟩ := primed_root_square F T m N s hN hs b hb ϖ hϖ u hε hn₁ v hv y hy
  have hsplit := primed_splits F T m N s hN hs b hb ϖ hϖ u hε hn₁ v hv
  obtain ⟨hgal,hcyc,hd,hχ,hM,hn,hbr⟩ :=
    B.cyclic_at_root φ hφ hφ₀ (2*b) b rfl (by omega) hp' _ he' (by simpa using hlt')
      N₁ s₁ hA hn₁ ϖ hϖ v y hy had ρ ξ hmodel hy0 hsq hsplit D χ hD
  letI : Algebra.IsSeparable T D.E := hgal.1
  let τ := induced T D.E χ
  obtain ⟨hx,hcard,hdi⟩ := Checked.CubicParameter.matched_twist_digits B hp' _ he' hlt'
    N₁ s₁ hA (s_order F T m s hs b hb u hε) hn₁ φ hφ hφ₀ had ρ ξ hmodel ϖ hϖ τ hM hn S₀ B₀
    (leading_s F T m N s hN hs b hb ϖ hϖ u hε)
    (leading_B_sq F T m N s hN hs b hb ϖ hϖ u hε hn₁)
  have hπ := automorphic_invariant F T ht m hp N s b hb u φ hφ ρ B ξ hmodel hA ψ hsc hu hξ
  have hst := BoundaryGaloisFactors.stable_selfTwists F T φ τ (4*b) ξ ρ hM hπ hφ hx
  refine ⟨hgal,hcyc,hd,hχ,hbr,?_,hn,hx,hcard,hdi,hM,hst,
    leading_form F T ht m N s hN hs b hb (by omega) ϖ hϖ ψ φ hφ hsc τ hM.2.1 hM.1 hst hdi⟩
  have ho := ord_index_top F T ht
  let r := Units.mk0 (eT:T) ((ord_ne_top_iff T).mp (by simp [ho]))
  have hi : ord T ((r⁻¹:Tˣ):T) = 0 := by
    rw [Units.val_inv_eq_inv_val,ord_inv,show ord T (r:T) = 0 from ho,neg_zero]
  have hinv (x : T) : (traceAddCharData F T ψ).character x =
      φ.character (((r⁻¹:Tˣ):T)⁻¹*x) := by
    rw [hsc,Units.val_inv_eq_inv_val,inv_inv,show (eT:T) = (r:T) from rfl,
      inv_mul_cancel_left₀ r.ne_zero]
  have hm := B.rescaled_model φ ρ ξ hmodel r⁻¹ hi _ hinv
  have hT := TameHighCoefficient.trace_conductor F T (ringChar.eq _ 3) ht ψ hψ
  exact (B.rescaled r⁻¹ hi).scale_match D _ hT hp' ρ ξ hm r ho φ hφ hsc χ hM

end GL3LLC.BoundaryTameBase

namespace GL3LLC.CubicParameter

open Polynomial GodementJacquet CubicResidueData CubicTwistResidue AutomorphicCubic
open BoundaryTameBase BoundaryTraceNormalization BoundaryTameSplittingCompletion2
open BoundaryPrimedQuartic ArtinTraceCharacter CompactInducedLine

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3] {m : ℕ}
  (A : CubicParameter F m)
  (T K : Type) [Field T] [Field K] [CharZero T]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F T] [Algebra F K] [Algebra A.E K] [Algebra T K]
  [ValuativeExtension F T] [ValuativeExtension A.E K] [ValuativeExtension T K]
  [IsScalarTower F A.E K] [IsScalarTower F T K] [CharP (ResidueField T) 3]
  [Module.Finite F T] [IsGalois F T] [Module.Finite A.E K] [Module.Finite T K]
  (ht : ¬ 3 ∣ Module.finrank F T) (hK : Module.finrank A.E K = Module.finrank F T)
  (he : ramificationIndex A.E K = ramificationIndex F T)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (had : A.IsAdapted ψ) (ξ : LocalQuasiCharData A.E)
  (ha : Agrees F A.E A.degree A.res A.pi A.uniformizer m A.θ ξ.character)
  (hc : ξ.conductor - 1 ≤ m/2)
  (hdeg : Module.finrank T K = 3) (hres : residueDegree T K = 1)
  (p : ringOfIntegers K) (hpK : (ValuativeRel.valuation K).IsUniformizer (p:K))
  (N s : F) (hA : A.Depressed N s)
  (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (e : ℤ) (he₀ : ord F (3:F) = (e:WithTop ℤ)) (hlt : (m:ℤ) < 6*e)

local notation "eT" => ramificationIndex F T
local notation "ψT" => traceAddCharData F T ψ
local notation "βK" => algebraMap A.E K A.β
local notation "ξK" => (ContinuousQuasiChar.compNorm (R := A.E) (S := K) ξ.character)

include ht hK he hψ hψ₀ hp had ha hc hA he₀ hlt in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3500 in
/-- Proposition 15.7 on the actual norm pullback of Lemma 15.6. Keep one
model and both additive characters for all primed roots simultaneously.
For every such root the normalized construction exists. Every output for
that root satisfies the conclusion, including the alternating form. -/
theorem tame_witness :
    ∃ (u : ringOfIntegers T) (hu₀ : ord T (u:T) = 0) (hε : residueMap T u ^ 2 = 1)
        (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
        (θ : simpleGroup T K hdeg hres p hpK (4*b) →* ℂˣ)
        (I : Subgroup (Group3 T)) (κ : I →* ℂˣ),
      let C : CubicParameter T (4*b) :=
        .mk K hdeg hres p hpK βK (hb ▸ A.pullback_order T K he) θ
      let B : CubicParameter T (4*b) :=
        .mk K hdeg hres p hpK (algebraMap T K (u:T) * βK)
          ((scaled_order T K βK u hu₀).trans (hb ▸ A.pullback_order T K he)) θ
      let π := rep I κ
      let N' := (u:T)^3 * algebraMap F T N
      let s' := (u:T)^2 * algebraMap F T s
      have hN' : ord T N' = ((-((4*b:ℕ):ℤ):ℤ):WithTop ℤ) :=
        N_order F T m N hN b hb u hε
      let R := fun (v : ringOfIntegers T) (y : ResidueField T) =>
        (v:T) = s' * (ϖ:T)^(2*b) ∧
        y^4 - residueMap T v * y^3 + residueMap T (leadingUnit T ϖ hϖ (4*b) N' hN')^2 = 0
      (u:T) = (eT:T) ∧ NormalizedPsi T φ ∧
      (∀ x : T, φ.character x = (ψT).character ((eT:T)⁻¹*x)) ∧
      C.IsAdapted ψT ∧ C.Model ψT π ξK ∧ B.IsAdapted φ ∧ B.Model φ π ξK ∧
      B.Depressed N' s' ∧ (∃ v y, R v y) ∧
      ∀ v y, R v y →
        (∃ (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E),
          B.NormalizedAtRoot φ hφ (2*b) N' hN' ϖ hϖ y ξK D χ) ∧
        ∀ (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E),
          B.NormalizedAtRoot φ hφ (2*b) N' hN' ϖ hϖ y ξK D χ →
          TameConclusion F T m N s hN hs b hb ϖ hϖ φ π B ξK ψ D χ := by
  obtain ⟨u,hu,hu₀,hε,φ,hφ,hφ₀,hsc⟩ := exists_normalized F T ht ψ hψ hψ₀
  obtain ⟨θ,I,κ,hC,hCM,hadB,hBM,hDep,_⟩ := A.boundary_norm_pullback T K ht hK he
    ψ hψ hp had ξ ha hc hdeg hres p hpK N s hA (4*b) hb u hu hu₀ φ hφ hsc
  rw [hu] at hsc
  refine ⟨u,hu₀,hε,φ,hφ,θ,I,κ,hu,hφ₀,hsc,hC,hCM,hadB,hBM,hDep,?_,?_⟩
  · obtain ⟨v,y,hv,hy,_⟩ := exists_primed_root F T m N s hN hs b hb ϖ hϖ u hε
      (N_order F T m N hN b hb u hε)
    exact ⟨v,y,hv,hy⟩
  let B : CubicParameter T (4*b) := .mk K hdeg hres p hpK (algebraMap T K (u:T) * βK)
    ((scaled_order T K βK u hu₀).trans (hb ▸ A.pullback_order T K he)) θ
  have hξ : ∀ (g : T ≃ₐ[F] T) (x y : B.Eˣ) (c : T),
      (x:B.E) = B.β + algebraMap T B.E c →
      (y:B.E) = B.β + algebraMap T B.E (g.symm c) → (ξK) y = (ξK) x := by
    intro g x y c hx hy
    change (x:K) = algebraMap T K (u:T) * βK + algebraMap T K c at hx
    change (y:K) = algebraMap T K (u:T) * βK + algebraMap T K (g.symm c) at hy
    rw [hu] at hx hy
    exact A.shifted_pullback T K ht hK ξ.character eT g x y c hx hy
  rintro v y ⟨hv,hy⟩
  exact ⟨normalized_primed_root F T ht m hp N s hN hs b hb ϖ hϖ u hε e he₀ hlt φ hφ hφ₀
    (rep I κ) B hadB ξK hBM hDep v hv y hy,
    cyclic_twists_at F T ht m hp N s hN hs b hb ϖ hϖ u hε e he₀ hlt φ hφ hφ₀
      (rep I κ) B hadB ξK hBM hDep ψ hψ v hv y hy hsc hu hξ⟩

end GL3LLC.CubicParameter
