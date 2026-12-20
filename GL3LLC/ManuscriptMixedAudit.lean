import GL3LLC.Main

/-!
# Mixed characteristic, §§13–16

The stability argument first uses a reverse uniformizer basis and
then treats arbitrary embeddings in coordinates of the common Iwahori
chain. The character slot of a field-only cubic parameter can be the
trivial homomorphism. Stability does not require simplicity or occurrence.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers Section17IwahoriTrace
open CubicResidueData StrictMatrixUniformizer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)

section Stability

/-- The same field element presented in the power basis of q. -/
noncomputable abbrev atUniformizer (q : ringOfIntegers D.E)
    (hq : (ValuativeRel.valuation D.E).IsUniformizer (q : D.E)) : CubicParameter F m :=
  .mk D.E D.degree D.res q hq D.β D.order 1

variable (hp : ¬ 3 ∣ m) (ι : D.E →ₐ[F] Mat F)
  (j : ℕ) (hsub : InIwahoriPower F (-(j:ℤ)) (ι D.β - A.matrix))

include hp in
/-- The depth of the parameter matrix alone forces compatibility
with the radical, by expanding into three terms of distinct valuations. -/
private theorem radical_of_bound (hβ : InIwahoriPower F (-(m:ℤ)) (ι D.β)) :
    ∀ x ∈ lattice D.E 1, IsIwahoriRadical F (ι x) := by
  intro x hx
  obtain ⟨p, rfl⟩ := StrictLayerTransfer.exists_expansion F D.E D.degree D.res m hp D.β D.order x
  have hterm (i : Fin 3) : InIwahoriPower F 1 (ι (p i • D.β ^ i.val)) := by
    by_cases hz : p i = 0
    · intro u v
      simp [hz]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hz)
    have ht := StrictLayerTransfer.terms_mem F D.E D.degree D.res m hp D.β D.order p 1 hx i
    rw [Algebra.smul_def, mem_lattice, ord_mul, ord_algebraMap,
      ramification_three F D.E D.degree D.res, ← hn, ord_pow, D.beta_order,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe,
      nsmul_eq_mul, nsmul_eq_mul] at ht
    have hs : InIwahoriPower F (3*n) (algebraMap F (Mat F) (p i)) := by
      rw [← D.embed.commutes, D.layer, mem_lattice, ord_algebraMap,
        ramification_three F D.E D.degree D.res, ← hn, ← WithTop.coe_nsmul, nsmul_eq_mul,
        WithTop.coe_le_coe]
      norm_num
    rw [Algebra.smul_def, map_mul, ι.commutes, map_pow]
    apply inIwahoriPower_antitone F _ (IwahoriTraceDual.mul_mem F hs
      (pow_mem F _ _ hβ i.val))
    simpa only [Nat.cast_ofNat, mul_comm (i.val:ℤ)] using ht
  rw [← one_iff_iwahoriRadical, map_sum, Fin.sum_univ_three]
  exact IwahoriUnits.add_mem F (IwahoriUnits.add_mem F (hterm 0) (hterm 1)) (hterm 2)

variable [CharZero F] [CharP (ResidueField F) 3]
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hp hsub ha hn in
/-- Simultaneous normalization without assuming the two simple-character
groups coincide. The polynomial image of the first uniformizer suffices
as an approximation for Hensel's lemma. -/
private theorem nearby_uniformizer (hj : j < m)
    (hι : ∀ r x, InIwahoriPower F r (ι x) ↔ x ∈ lattice D.E r) :
    ∃ (q : ringOfIntegers D.E) (hq : (ValuativeRel.valuation D.E).IsUniformizer (q : D.E)),
      (D.atUniformizer q hq).Normalized a ∧
      InIwahoriPower F ((m:ℤ)-j+1) (A.embed (A.pi:A.E) - ι (q:D.E)) := by
  let l := (m:ℤ)-j
  have hl : 0 < l := by unfold l; omega
  have hsub' : InIwahoriPower F (l-m) (A.embed A.β - ι D.β) := by
    rw [show l-m = -(j:ℤ) by unfold l; omega]
    simpa only [neg_sub] using IwahoriUnits.neg_mem F hsub
  obtain ⟨p, hp', hc⟩ := StrictLayerTransfer.transfer_order F A.E D.E A.degree A.res
    A.embed ι A.layer hι m hp A.β D.β A.order D.order l hl hsub'
    1 (A.pi:A.E) (ord_uniformizer A.E A.uniformizer)
  have hP := (A.layer 1 (A.pi:A.E)).mpr ((mem_lattice A.E).mpr
    (ord_uniformizer A.E A.uniformizer).ge)
  have hpι := (hι 1 p).mpr ((mem_lattice D.E).mpr hp'.ge)
  have hm := (A.layer (-(m:ℤ)) A.β).mpr ((mem_lattice A.E).mpr A.order.ge)
  have hpow := pow_sub_mem F 1 l _ _ hP hpι hc m
  have hmul := mul_sub_mem F hm (pow_mem F 1 _ hpι m) hsub' hpow
  rw [one_mul, neg_add_cancel, add_zero, ← map_pow, ← map_pow, ← map_mul,
      ← map_mul, show A.β * (A.pi:A.E)^m = _ from hn, A.embed.commutes] at hmul
  have hlead : D.β * p^m - algebraMap F D.E (teichmuller F a:F) ∈ lattice D.E l := by
    rw [← hι, map_sub, map_mul, map_pow, ι.commutes]
    simpa only [neg_sub, map_mul, map_pow] using IwahoriUnits.neg_mem F hmul
  let p₀ : ringOfIntegers D.E :=
    ⟨p, (mem_lattice_zero_iff D.E).mp (by rw [mem_lattice, hp']; simp)⟩
  obtain ⟨q, hq, hqp, he⟩ := D.choose_uniformizer p₃ hp p₀
    ((ord_eq_one_iff_isUniformizer D.E p).mp hp') a ha l hl hlead
  have hq' := (hι (l+1) _).mpr hqp
  rw [map_sub] at hq'
  refine ⟨q, hq, he, ?_⟩
  simpa only [p₀, sub_sub_sub_cancel_right] using IwahoriUnits.sub_mem F hc hq'

include hp hsub hψ₀ ha hn in
set_option maxHeartbeats 1800000 in
/-- Lemma 13.6 for an arbitrary second embedding, up to and including
m = 2w. Even the depth at the second argument follows from the first. -/
theorem correction_stability (w : ℕ) (hA : A.HasDifferent w) (hD : D.HasDifferent w)
    (hlo : 2*w ≤ m) (hhi : m < 3*w) (hj : 0 < j) (hl : w < m-j) :
    ∃ (q : ringOfIntegers D.E) (hq : (ValuativeRel.valuation D.E).IsUniformizer (q:D.E)),
      (D.atUniformizer q hq).Normalized a ∧
      InIwahoriPower F ((m:ℤ)-j+1) (A.embed (A.pi:A.E) - ι (q:D.E)) ∧
      ∃ (k : ContinuousQuasiChar A.E) (k' : ContinuousQuasiChar D.E),
        A.IsCorrection ψ hψ w a k ∧ (D.atUniformizer q hq).IsCorrection ψ hψ w a k' ∧
        ∀ f : Polynomial F, f.natDegree ≤ 2 → Polynomial.aeval A.β f ∈ lattice A.E (j:ℤ) →
          ∀ (u : A.Eˣ) (v : D.Eˣ), (u:A.E) = 1 + Polynomial.aeval A.β f →
            (v:D.E) = 1 + Polynomial.aeval D.β f → k' v = k u := by
  have hβ : InIwahoriPower F (-(m:ℤ)) (ι D.β) := by
    have hm := (A.layer (-(m:ℤ)) A.β).mpr ((mem_lattice A.E).mpr A.order.ge)
    have hc := inIwahoriPower_antitone F (show -(m:ℤ) ≤ -(j:ℤ) by omega) hsub
    simpa only [sub_add_cancel] using IwahoriUnits.add_mem F hc hm
  have hrad := D.radical_of_bound hp ι hβ
  have hι := CubicEmbeddingConjugacy.map_layer_iff F D.E D.degree D.res ι hrad
  obtain ⟨q,hq,hn',hc⟩ := A.nearby_uniformizer D hp ι j hsub a ha hn (by omega) hι
  let B := D.atUniformizer q hq
  have hB : B.HasDifferent w := D.different_at ψ hψ p₃ q hq w hD
  obtain ⟨k,hk⟩ := A.exists_corrector_weak ψ hψ hψ₀ hp w hA hlo hhi a ha
  obtain ⟨k',hk'⟩ := B.exists_corrector_weak ψ hψ hψ₀ hp w hB hlo hhi a ha
  obtain ⟨g,_,_,hg⟩ := CubicEmbeddingConjugacy.exists_conjugator F D.E D.degree D.res q hq ι hrad
  have he : B.embedAt g = ι := by
    apply AlgHom.ext
    intro x
    rw [B.embedAt_apply]
    exact hg x
  have hBg : ∀ r x, InIwahoriPower F r (B.embedAt g x) ↔ x ∈ lattice B.E r := by
    rw [he]; exact hι
  have hclose : InIwahoriPower F ((m:ℤ)-j+1) (A.embed (A.pi:A.E) - B.embedAt g (B.pi:B.E)) := by
    rw [he]; exact hc
  refine ⟨q,hq,hn',hc,k,k',hk,hk',?_⟩
  intro f hf hfu u v hu hv
  have hsub' : InIwahoriPower F ((m:ℤ)-j-m) (A.embed A.β - ι D.β) := by
    rw [show (m:ℤ)-j-m = -(j:ℤ) by omega]
    simpa only [neg_sub] using IwahoriUnits.neg_mem F hsub
  let p (i : Fin 3) := f.coeff i.val
  have hf' : f.natDegree < 3 := by omega
  have hfa : Polynomial.aeval A.β f = ∑ i, p i • A.β ^ i.val := by
    rw [Polynomial.aeval_eq_sum_range' hf', ← Fin.sum_univ_eq_sum_range]
  have hfd : Polynomial.aeval D.β f = ∑ i, p i • D.β ^ i.val := by
    rw [Polynomial.aeval_eq_sum_range' hf', ← Fin.sum_univ_eq_sum_range]
  obtain ⟨hfv,hdiff⟩ := StrictLayerTransfer.transfer_sum F A.E D.E A.degree A.res
    A.embed ι A.layer hι m hp A.β D.β A.order D.order ((m:ℤ)-j) (by omega) hsub'
    p j (hfa ▸ hfu)
  rw [← hfd] at hfv
  rw [← hfa, ← hfd] at hdiff
  have hum : u ∈ unitFiltration A.E j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hu, add_sub_cancel_left]; exact hfu
  have hvm : v ∈ unitFiltration D.E j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, hv, add_sub_cancel_left]; exact hfv
  symm
  apply A.corrector_agreement B g hBg ψ hψ p₃ w a standardPsi0 k k' hk hk'
    (A.compatible_standard ψ hψ hψ₀) (B.compatible_standard ψ hψ hψ₀) j hj hlo hl hclose u v hum hvm
  rw [he]
  change InIwahoriPower F _ (A.embed (u:A.E) - ι (v:D.E))
  rw [hu, hv, map_add, map_add, map_one, map_one, add_sub_add_left_eq_sub]
  exact inIwahoriPower_antitone F (by omega) hdiff


open Section17StratumConjugation IwahoriNormalizer

variable (ρ : A.E →ₐ[F] Mat F)

omit [CharZero F] [CharP (ResidueField F) 3] in
include hp in
private theorem order_of_normalizing_parameter
    (hnorm : ∀ X : Mat F, InIwahoriPower F 0 X →
      InIwahoriPower F 0 (ρ A.β * X * ρ A.β⁻¹)) :
    InIwahoriPower F (-(m:ℤ)) (ρ A.β) := by
  let u := Units.map ρ.toMonoidHom A.paramUnit
  have hu : u.val = ρ A.β := rfl
  have hi : (u⁻¹).val = ρ A.β⁻¹ := rfl
  obtain ⟨r,hr⟩ := (mem_K F u).mp
    (mem_K_of_preserves_order F u (by rw [hu,hi]; exact hnorm))
  have he : minpoly F A.β = (ρ A.β).charpoly := by
    apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · rw [← minpoly.algHom_eq ρ ρ.injective]
      exact Matrix.minpoly_dvd_charpoly _
    · rw [A.minpoly_degree hp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · exact (minpoly.monic (Algebra.IsIntegral.isIntegral A.β)).trans
        (Matrix.charpoly_monic _).symm
  have hd : (ρ A.β).det = A.N := by
    rw [Matrix.det_eq_sign_charpoly_coeff, ← he, A.minpoly_cubic hp,
      Polynomial.coeff_zero_eq_eval_zero]
    norm_num [N]
  have hr' := hr.det_order
  rw [hu, hd, A.norm_order] at hr'
  have hrr : -(m:ℤ) = r := WithTop.coe_injective hr'
  rw [hrr, ← hu]
  exact hr.1

include hp hψ₀ ha hn in
set_option maxHeartbeats 1200000 in
/-- Lemma 13.6 without a prescribed embedding of either field. It
suffices for conjugation by the first parameter to preserve the order.
Every cubic Iwahori order is written in coordinates of its lattice chain. -/
theorem correction_stability_of_normalizes
    (hnorm : ∀ X : Mat F, InIwahoriPower F 0 X →
      InIwahoriPower F 0 (ρ A.β * X * ρ A.β⁻¹))
    (hc : InIwahoriPower F (-(j:ℤ)) (ι D.β - ρ A.β))
    (w : ℕ) (hA : A.HasDifferent w) (hD : D.HasDifferent w)
    (hlo : 2*w ≤ m) (hhi : m < 3*w) (hj : 0 < j) (hl : w < m-j) :
    ∃ (q : ringOfIntegers D.E) (hq : (ValuativeRel.valuation D.E).IsUniformizer (q:D.E)),
      (D.atUniformizer q hq).Normalized a ∧
      InIwahoriPower F ((m:ℤ)-j+1) (ρ (A.pi:A.E) - ι (q:D.E)) ∧
      ∃ (k : ContinuousQuasiChar A.E) (k' : ContinuousQuasiChar D.E),
        A.IsCorrection ψ hψ w a k ∧ (D.atUniformizer q hq).IsCorrection ψ hψ w a k' ∧
        ∀ f : Polynomial F, f.natDegree ≤ 2 → Polynomial.aeval A.β f ∈ lattice A.E (j:ℤ) →
          ∀ (u : A.Eˣ) (v : D.Eˣ), (u:A.E) = 1 + Polynomial.aeval A.β f →
            (v:D.E) = 1 + Polynomial.aeval D.β f → k' v = k u := by
  have hr := A.order_of_normalizing_parameter hp ρ hnorm
  have hrad := A.radical_of_bound hp ρ hr
  obtain ⟨g,hg,hg',hρ⟩ := CubicEmbeddingConjugacy.exists_conjugator F A.E A.degree A.res
    A.pi A.uniformizer ρ hrad
  have hg₀ : HasShift F 0 g := ⟨hg,by rwa [neg_zero]⟩
  have hback (x : A.E) : (g⁻¹).val * ρ x * g.val = A.embed x := by
    rw [← hρ, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  let ι' := conjugatedEmbedding F g ι
  have hc' : InIwahoriPower F (-(j:ℤ)) (ι' D.β - A.matrix) := by
    have ht := hg₀.inv.conj hc
    rw [inv_inv, mul_sub, sub_mul, hback] at ht
    unfold ι'
    rw [conjugatedEmbedding_apply]
    exact ht
  obtain ⟨q,hq,hq',hclose,hrest⟩ := A.correction_stability D hp ι' j hc'
    ψ hψ hψ₀ a ha hn w hA hD hlo hhi hj hl
  refine ⟨q,hq,hq',?_,hrest⟩
  have ht := hg₀.conj hclose
  unfold ι' at ht
  rw [conjugatedEmbedding_apply, mul_sub, sub_mul, ← mul_assoc g.val ((g⁻¹).val * ι (q:D.E)),
    ← mul_assoc g.val (g⁻¹).val,
    Units.mul_inv, one_mul, mul_assoc (ι (q:D.E)), Units.mul_inv, mul_one] at ht
  rw [← hρ]
  exact ht

end Stability

section Adaptedness

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (h : ℕ) (hm : m = 2*h) (hp : ¬ 3 ∣ m)

include hm hp in
private theorem adapted_half_value (had : D.IsAdapted ψ)
    (u : D.Eˣ) (hu : u ∈ unitFiltration D.E h) (hu' : u ∈ unitFiltration D.E 1) :
    D.PrincipalValue u hu' =
      ψ.character (Algebra.trace F D.E (D.β * ((u:D.E) - 1))) := by
  have hh : 0 < h := by omega
  have huH := AutomorphicCubic.principal_mem_simple F D.E D.degree D.res D.pi D.uniformizer m u hu'
  have huU := (IwahoriPlaneField.embUnit_mem_U_iff F D.E D.degree D.res D.pi D.uniformizer h hh u).mpr hu
  have hv := had.2 h hh hm _ huH huU
  refine hv.trans ?_
  rw [← trace_emb F D.E D.degree D.res D.pi D.uniformizer, map_mul, map_sub, map_one]
  rfl

include hm hp in
/-- Line 2976. A top-layer correction with the stated conductor
precludes adaptedness of the same simple character at the new parameter. -/
theorem corrected_not_adapted (k : ContinuousQuasiChar D.E)
    (hk : IsMultiplicativeConductor D.E k (h+1))
    (hl : D.LinearProduct ψ h k) : ¬ D.IsAdapted ψ := by
  intro had
  obtain ⟨u, hu, hu₀⟩ := hk.exists_ne_one_of_lt (Nat.lt_succ_self h)
  have hu' := unitFiltration_antitone D.E (show 1 ≤ h by omega) hu
  have he := (hl u hu hu').trans (D.adapted_half_value ψ h hm hp had u hu hu').symm
  change D.PrincipalValue u hu' * k u = D.PrincipalValue u hu' at he
  exact hu₀ (mul_left_cancel (he.trans (mul_one _).symm))

variable [CharZero F] (hchar : residueCharacteristic F = 3)
  (e : ℤ) (he : ord F (3:F) = (e:WithTop ℤ))
  (hd : A.HasDifferent h) (had : A.IsAdapted ψ)

include hm hp hψ had in
private theorem pure_cross_trace (g : Group3 F) (hAD : A.SameAt D g)
    (hD : D.Depressed A.N 0) (had' : D.IsAdapted ψ) :
    (A.matrix * D.embedAt g D.β).trace ∈ lattice F (1-(h:ℤ)) := by
  have hh : 0 < h := by omega
  let t := (A.matrix * D.embedAt g D.β).trace
  have heq (z : F) (hz : z ∈ lattice F (h:ℤ)) : ψ.character (z * t) = 1 := by
    have hz' : algebraMap F D.E z ∈ lattice D.E (3*(h:ℤ)) := by
      rw [mem_lattice, ord_algebraMap, ramification_three F D.E D.degree D.res]
      have h3 := nsmul_le_nsmul_right ((mem_lattice F).mp hz) 3
      simpa only [← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat] using h3
    have hx : z • D.β ∈ lattice D.E (h:ℤ) := by
      rw [Algebra.smul_def]
      exact lattice_antitone D.E (by omega) (mul_mem_lattice D.E hz'
        ((mem_lattice D.E).mpr D.beta_order.ge))
    let u := positiveUnitOfLattice D.E hh ⟨_,hx⟩
    have hu' := unitFiltration_antitone D.E hh u.property
    have hθ := (A.boundary_theta D ψ h hh hm g hAD had _ u.property hu').symm.trans
      (D.adapted_half_value ψ h hm hp had' _ u.property hu')
    rw [show (u.val:D.E) = 1 + z • D.β from coe_positiveUnitOfLattice D.E hh _,
      add_sub_cancel_left, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_smul_comm, ← pow_two, map_smul, D.depressed_trace_sq hp A.N 0 hD,
      mul_zero, smul_zero] at hθ
    simpa [t] using hθ
  by_cases ht : t = 0
  · change t ∈ _
    simp [ht]
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr ht)
  have hv : AddCharTrivialOnLattice F ψ.character (r+h) := by
    intro z hz
    simpa only [div_mul_cancel₀ _ ht] using
      heq (z/t) ((div_mem_lattice_iff F t z r h hr.symm).mpr hz)
  have hl := (ψ.trivialOnLattice_iff _).mp hv
  change t ∈ _
  rw [mem_lattice, ← hr, WithTop.coe_le_coe]
  omega

include hm hp hψ had hd hchar he in
set_option maxHeartbeats 1200000 in
/-- Lines 2813–2826. At equality the pure companion gives the same
simple character, but does not preserve adaptedness. Newton's identity
recovers the obstruction from the trace of the squared perturbation. -/
theorem pure_companion_not_adapted :
    ∃ (D : CubicParameter F m) (g : Group3 F),
      A.SameAt D g ∧ D.IsSimple ψ ∧ D.Depressed A.N 0 ∧
      InIwahoriPower F (-(h:ℤ)) (D.embedAt g D.β - A.matrix) ∧ ¬ D.IsAdapted ψ := by
  have hh₀ : 0 < h := by omega
  obtain ⟨ht,hs⟩ := A.lower_bounds hp h hd hchar
  obtain ⟨X,hX,hpoly⟩ := A.depressed_companion hp A.second A.tr (A.cubic_relation hp)
    0 (-(h:ℤ)) (lattice_antitone A.E (by omega) ht)
    (by rw [sub_zero]; exact lattice_antitone A.E (by omega) hs)
  obtain ⟨D,g,hAD,hsD,_,hDX⟩ :=
    ClassicalAdjustment.vary A ψ hψ hchar hp (A.minimal hp) had.1 h hd h (by omega) _ hX
  rw [add_sub_cancel] at hDX
  have hD := D.depressed_of_matrix g X hDX A.N 0 hpoly
  rw [← hDX] at hX
  refine ⟨D,g,hAD,hsD,hD,hX,?_⟩
  intro had'
  have hmix := A.pure_cross_trace D ψ hψ h hm hp had g hAD hD had'
  have htr := A.trace_difference D g h hX
  rw [show D.tr = 0 from D.depressed_trace hp A.N 0 hD, zero_sub] at htr
  have ht2 : A.tr^2 ∈ lattice F (1-(h:ℤ)) := by
    have hh := mul_mem_lattice F htr htr
    rw [neg_mul_neg, ← pow_two] at hh
    exact lattice_antitone F (by omega) hh
  have hvar := IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hX hX)
  have hAA : (A.matrix * A.matrix).trace = A.tr^2 - 2*A.second := by
    change (A.embed A.β * A.embed A.β).trace = _
    rw [← pow_two, ← map_pow, trace_emb, A.trace_sq_second hp]
  have hDD : (D.embedAt g D.β * D.embedAt g D.β).trace = 0 := by
    rw [← pow_two, ← map_pow, embedAt_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul, trace_emb, D.depressed_trace_sq hp A.N 0 hD, mul_zero]
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      hAA, hDD, Matrix.trace_mul_comm (D.embedAt g D.β) A.matrix] at hvar
  have h2 : 2*A.second ∈ lattice F (1-(h:ℤ)) := by
    convert sub_mem_lattice F (sub_mem_lattice F (sub_mem_lattice F ht2 hmix) hmix)
      (lattice_antitone F (by omega) hvar) using 1
    ring
  have ho : ord F (2:F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num) (by rw [hchar]; norm_num)
  rw [mem_lattice, ord_mul, ho, zero_add, A.second_exact hp h hd hchar e he hm,
    WithTop.coe_le_coe] at h2
  omega

end Adaptedness

end GL3LLC.CubicParameter


namespace GL3LLC.BoundaryProjectiveTwist

open LocalWeil BoundaryCharacterAction BoundaryOcticPlane BoundaryTameSplittingCompletion2
open BoundaryTameDescent BoundaryResidueRootPlane BoundaryTraceNormalization ArtinTraceCharacter

section Algebra

variable {K : Type} [Field K] [CharP K 3] {S B ε : K}
local notation "ι" => ZMod.castHom (dvd_refl 3) K

private theorem prime_value (x : K) (hx : x^3 = x) : ∃ z : ZMod 3, ι z = x := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  have hsq : x^2 = (1:K)^2 := by
    apply mul_right_cancel₀ h
    rw [one_pow, one_mul, ← pow_succ]
    exact hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · exact ⟨1, by simp [h']⟩
  · exact ⟨-1, by simp [h']⟩

private theorem root_radical (hB : B ≠ 0)
    (hdim : Module.finrank (ZMod 3) (boundaryRootModule S B) = 2)
    (x : boundaryRootModule S B)
    (h : ∀ y : boundaryRootModule S B, boundaryRootPairing B x.val y.val = 0) : x = 0 := by
  let e : TwistPlane ≃ₗ[ZMod 3] boundaryRootModule S B :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim]; simp [TwistPlane])
  let P : BoundaryLeadingRootPlane K S B :=
    { root := fun v => (e v).val
      root_zero := by simp
      root_add := by intro a b; simp
      root_injective := Subtype.val_injective.comp e.injective
      root_equation := fun v => (e v).property }
  obtain ⟨v,rfl⟩ := e.surjective x
  rw [boundaryRootPairing_nondegenerate P hB v (fun w => h (e w)), map_zero]

private theorem form_on_digits {X : Type} [CommGroup X] (hB : B ≠ 0) (hε : ε^2 = 1)
    (hdim : Module.finrank (ZMod 3) (boundaryRootModule S B) = 2)
    (e : X ≃* Multiplicative (boundaryRootModule S B)) :
    ∃ P : X → X → ZMod 3,
      (∀ x y, ι (P x y) = ε * boundaryRootPairing B (e x).toAdd.val (e y).toAdd.val) ∧
      (∀ x, P x x = 0) ∧
      (∀ x y z, P (x*y) z = P x z + P y z) ∧ (∀ x y z, P x (y*z) = P x y + P x z) ∧
      (∀ x, (∀ y, P x y = 0) → x = 1) := by
  have hε₀ : ε ≠ 0 := fun h => by simp [h] at hε
  have hε₃ : ε^3 = ε := by rw [show 3 = 2+1 from rfl, pow_succ, hε, one_mul]
  have hv (x y : X) :
      ∃ z : ZMod 3, ι z = ε * boundaryRootPairing B (e x).toAdd.val (e y).toAdd.val := by
    apply prime_value
    rw [mul_pow, hε₃, boundaryRootPairing_cube_eq_self hB
      ((mem_boundaryRootModule _ _ _).mp (e x).toAdd.property)
      ((mem_boundaryRootModule _ _ _).mp (e y).toAdd.property)]
  choose P hP using hv
  refine ⟨P,hP,?_,?_,?_,?_⟩
  · intro x
    apply (ι).injective
    rw [hP, boundaryRootPairing_self, mul_zero, map_zero]
  · intro x y z
    apply (ι).injective
    rw [hP, map_add, hP, hP, map_mul, toAdd_mul, Submodule.coe_add,
      boundaryRootPairing_add_left, mul_add]
  · intro x y z
    apply (ι).injective
    rw [hP, map_add, hP, hP, map_mul, toAdd_mul, Submodule.coe_add,
      boundaryRootPairing_add_right, mul_add]
  · intro x hx
    apply e.injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    apply root_radical hB hdim
    intro v
    obtain ⟨y,hy⟩ := e.surjective (Multiplicative.ofAdd v)
    have h := hP x y
    rw [hx, map_zero, hy, toAdd_ofAdd] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hε₀

end Algebra

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (ht : ¬ 3 ∣ Module.finrank F T)
  (m : ℕ) (N s : F) (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b) (hb₀ : 0 < b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (ψ : LocalAddCharData F) (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  (hsc : ∀ x : T, φ.character x =
    (traceAddCharData F T ψ).character ((ramificationIndex F T:T)⁻¹ * x))
  (τ : FDRep ℂ (W T)) (hsmooth : smooth T τ) (hd : Module.finrank ℂ τ = 3)
  (hx : ∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ)

local notation "ℓ" => (ϖ:T)^b
local notation "H₀" => BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ
local notation "S₀" => scaledS F T m N s hN hs ℓ H₀
local notation "B₀" => scaledB F T m N s hN hs ℓ H₀
local notation "ε" => (ramificationIndex F T : ResidueField T)
local notation "ι" => ZMod.castHom (dvd_refl 3) (ResidueField T)
local notation "R" => relabel F T τ hsmooth hd hx
local notation "J" => selfTwistsEquiv T τ hsmooth hd

include ht hb₀ hφ hsc in
set_option maxHeartbeats 2000000 in
/-- Proposition 15.7, lines 3581–3586. For the data constructed by
boundary_extension, exhibit the actual prime-field form on Weil self-twists.
The digit equivalence uses the normalized additive character. Multiplication
by the residue of the index converts back to trace-character digits. -/
theorem leading_form
    (hdigits : BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ) S₀ B₀) :
    ∃ (C : SelfTwist.X τ ≃* Multiplicative (boundaryRootModule S₀ B₀))
      (P : SelfTwist.X τ → SelfTwist.X τ → ZMod 3),
      (∀ x : SelfTwist.X τ, ∃ (c : T) (r : ringOfIntegers T), (r:T) = c * ℓ ∧
        (∀ u ∈ unitFiltration T (b/2+1), ((J).symm x).val u =
          (traceAddCharData F T ψ).character (c * ((u:T)-1))) ∧
        residueMap T r = ε * (C x).toAdd.val) ∧
      (∀ x y, ι (P x y) = ε * boundaryRootPairing B₀ (ε * (C x).toAdd.val)
        (ε * (C y).toAdd.val)) ∧
      (∀ x, P x x = 0) ∧
      (∀ x y z, P (x*y) z = P x z + P y z) ∧ (∀ x y z, P x (y*z) = P x y + P x z) ∧
      (∀ x, (∀ y, P x y = 0) → x = 1) ∧
      (∀ g x, (C (R g x)).toAdd = planeAction F T m N s hN hs ℓ H₀ g.symm (C x).toAdd) ∧
      ∀ g x y, P (R g x) (R g y) = P x y := by
  obtain ⟨e,he⟩ := hdigits
  let C := (J).symm.trans e
  have hε := index_square F T ht
  obtain ⟨P,hP,halt,hl,hr,hnd⟩ := form_on_digits (scaledB_ne_zero F T m N s hN hs ℓ H₀)
    hε (BoundaryOcticPlane.finrank F T m N s hN hs ℓ H₀) C
  have hact (g : T ≃ₐ[F] T) (x : SelfTwist.X τ) :
      (C (R g x)).toAdd = planeAction F T m N s hN hs ℓ H₀ g.symm (C x).toAdd :=
    digit_equivariant F T m N s hN hs b hb₀ ϖ hϖ H₀ φ hφ g
      (BoundaryCompositum.normalized_trace_invariant F T ψ φ hsc g)
      (selfTwists T τ) e he ((J).symm x) ((J).symm (R g x))
      (relabel_pull F T τ hsmooth hd hx g x)
  refine ⟨C,P,?_,?_,halt,hl,hr,hnd,hact,?_⟩
  · intro x
    obtain ⟨c,r,hrc,hlin,hrx⟩ := he ((J).symm x)
    let w : ringOfIntegers T := ⟨(ramificationIndex F T:T)⁻¹,
      (ord_nonneg_iff_mem_integer T _).mp (by rw [ord_inv, ord_index_top F T ht, neg_zero])⟩
    have hw : (ramificationIndex F T : ringOfIntegers T) * w = 1 :=
      by
        apply Subtype.ext
        change (ramificationIndex F T:T) * (ramificationIndex F T:T)⁻¹ = 1
        exact mul_inv_cancel₀ ((ord_ne_top_iff T).mp (by rw [ord_index_top F T ht]; simp))
    have hw' : residueMap T w = ε := by
      have heq := congrArg (residueMap T) hw
      rw [map_mul, map_one, map_natCast] at heq
      rw [← one_mul (residueMap T w), ← hε, pow_two, mul_assoc, heq, mul_one]
    refine ⟨(w:T)*c,w*r,?_,?_,?_⟩
    · change (w:T)*(r:T) = _
      rw [hrc, mul_assoc]
    · intro u hu
      rw [hlin u hu, hsc, mul_assoc]
    · rw [map_mul, hw', hrx]; rfl
  · intro x y
    rw [hP]
    have hε' : ε^3 = ε := by rw [show 3 = 2+1 from rfl, pow_succ, hε, one_mul]
    unfold boundaryRootPairing
    rw [mul_pow, mul_pow, hε',
      show ε * (C x).toAdd.val ^ 3 * (ε * (C y).toAdd.val) =
        ε^2 * ((C x).toAdd.val ^ 3 * (C y).toAdd.val) by ring,
      show ε * (C x).toAdd.val * (ε * (C y).toAdd.val ^ 3) =
        ε^2 * ((C x).toAdd.val * (C y).toAdd.val ^ 3) by ring, hε, one_mul, one_mul]
  · intro g x y
    apply (ι).injective
    rw [hP, hP, hact, hact, BoundaryOcticPairing.pairing_invariant]

end GL3LLC.BoundaryProjectiveTwist


namespace GL3LLC.BoundaryOcticPlane

open BoundaryResidueAction BoundaryResidueRootPlane CubicTwistResidue
open BoundaryTameSplittingCompletion2

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (m h : ℕ) (hm : m = 2*h) (N s : F)
  (hN : ord F N = ((-(m:ℤ) : ℤ) : WithTop ℤ))
  (hs : ord F s = ((-(h:ℤ) : ℤ) : WithTop ℤ))
  [Polynomial.IsSplittingField F T (integralBoundaryOctic s N)]
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (ℓ : T) (hℓ : ord T ℓ = (((ramificationIndex F T * m / 4 : ℕ) : ℤ) : WithTop ℤ))

local notation "ι" => algebraMap F T
local notation "ι₀" => algebraMap (ringOfIntegers F) (ringOfIntegers T)
local notation "H" => (Or.inr (Exists.intro h (And.intro hm hs)))
local notation "S₀" => scaledS F T m N s hN H ℓ hℓ
local notation "B₀" => scaledB F T m N s hN H ℓ hℓ
local notation "V" => boundaryRootModule S₀ B₀
local notation "C" => extensionResidueMap F T (residueMap F (leadingUnit F ϖ hϖ h s hs))
local notation "D" => extensionResidueMap F T (residueMap F (leadingUnit F ϖ hϖ m N hN))

set_option maxHeartbeats 1600000 in
/-- Lines 3475–3478 and 3714. Change the scale of the graded plane
back to the original base uniformizer. This gives the four roots of
the original quartic in the upper residue field, with precisely the
sign pairs as fibers and the ordinary residue action on the roots. -/
theorem base_projective :
    ∃ u : ResidueField T, u ≠ 0 ∧ u * S₀ = C ∧ u^2 * B₀ = D ∧
      (∀ y : ResidueField T, y^4 - C*y^3 + D^2 = 0 ↔
        ∃ x : V, x ≠ 0 ∧ y = C + u*x.val^2) ∧
      (∀ x y : V, C + u*x.val^2 = C + u*y.val^2 ↔ x = y ∨ x = -y) ∧
      ∀ (g : Gal(T/F)) (x : V),
        C + u*((planeAction F T m N s hN H ℓ hℓ g x).val)^2 =
        action F T g (C + u*x.val^2) := by
  have ho : ord T ((ι (ϖ:F))^h / ℓ^2) = 0 := by
    have hd := four_dvd F T m N s hN H
    have hh : ramificationIndex F T * m = 2 * (h * ramificationIndex F T) := by
      rw [hm]; ring
    rw [ord_div, ord_pow, ord_algebraMap, ord_uniformizer F hϖ, ord_pow, hℓ]
    change h • ramificationIndex F T • ((1:ℤ) : WithTop ℤ) -
      2 • (((ramificationIndex F T * m / 4 : ℕ):ℤ) : WithTop ℤ) = ((0:ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Nat.cast_mul]
    have he : ((h * ramificationIndex F T:ℕ):ℤ) = (2:ℕ) * (((ramificationIndex F T * m / 4 : ℕ):ℤ)) := by omega
    rw [he]
    exact (show ∀ z : ℤ, (z : WithTop ℤ) - z = ((0:ℤ) : WithTop ℤ) from by intro z; simp) _
  have hℓ₀ : ℓ ≠ 0 := (ord_ne_top_iff T).mp (by rw [hℓ]; exact WithTop.coe_ne_top)
  let w : ringOfIntegers T := ⟨_,(ord_nonneg_iff_mem_integer T _).mp ho.ge⟩
  let u := residueMap T w
  have hu : u ≠ 0 := by
    rw [show u = residueMap T w from rfl, Ne, residueMap_eq_zero_iff, mem_lattice]
    change ¬ ((1:ℤ):WithTop ℤ) ≤ ord T ((ι (ϖ:F))^h / ℓ^2)
    rw [ho]
    norm_num
  have hbase (a : ringOfIntegers F) :
      extensionResidueMap F T (residueMap F a) = residueMap T (ι₀ a) :=
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation T) a
  have hC : u * S₀ = C := by
    unfold u scaledS reduce
    rw [hbase, ← map_mul]
    apply congrArg (residueMap T)
    apply Subtype.ext
    change (ι (ϖ:F))^h / ℓ^2 * (ι s * ℓ^2) = ι (s * (ϖ:F)^h)
    rw [map_mul, map_pow]
    field_simp
  have hD : u^2 * B₀ = D := by
    unfold u scaledB reduce
    rw [hbase, ← map_pow, ← map_mul]
    apply congrArg (residueMap T)
    apply Subtype.ext
    change ((ι (ϖ:F))^h / ℓ^2)^2 * (ι N * ℓ^4) = ι (N * (ϖ:F)^m)
    rw [map_mul, map_pow, hm, mul_comm 2 h, pow_mul]
    field_simp
  refine ⟨u,hu,hC,hD,?_,?_,?_⟩
  · intro y
    have hz : y^4 - C*y^3 + D^2 = 0 ↔
        (y/u)^4 - S₀*(y/u)^3 + B₀^2 = 0 := by
      rw [← hC, ← hD]
      field_simp
      rw [mul_zero]
    rw [hz, BoundaryOcticLines.quartic_iff _ _
      (scaledB_ne_zero F T m N s hN H ℓ hℓ) (splits F T m N s hN H ℓ hℓ)]
    constructor
    · rintro ⟨t,ht,ht₀,hy⟩
      obtain ⟨a,ha⟩ := (digitEquiv F T m N s hN H ℓ hℓ).surjective ⟨t,ht,ht₀⟩
      have he : digit F T m N s hN H ℓ hℓ a = t := congrArg Subtype.val ha
      let x : V := ⟨_,digit_mem F T m N s hN H ℓ hℓ a⟩
      refine ⟨x,fun hx => ht₀ (he.symm.trans (congrArg Subtype.val hx)),?_⟩
      rw [div_eq_iff hu] at hy
      rw [hy, ← hC, show x.val = t from he]
      ring
    · rintro ⟨x,hx,rfl⟩
      obtain hx' | ⟨a,ha⟩ := zero_or_digit F T m N s hN H ℓ hℓ x
      · exact (hx (Subtype.ext hx')).elim
      refine ⟨_, (digitEquiv F T m N s hN H ℓ hℓ a).property.1,
        (digitEquiv F T m N s hN H ℓ hℓ a).property.2,?_⟩
      change (C + u*x.val^2)/u = S₀ + (digit F T m N s hN H ℓ hℓ a)^2
      rw [ha, div_eq_iff hu, ← hC]
      ring
  · intro x y
    rw [add_right_inj, mul_right_inj' hu, sq_eq_sq_iff_eq_or_eq_neg]
    exact or_congr Subtype.val_injective.eq_iff
      (Subtype.val_injective.eq_iff (a := x) (b := -y))
  · intro g x
    have hg : g ℓ ≠ 0 := (map_ne_zero_iff g g.injective).mpr hℓ₀
    have hc : action F T g C = C := fixes_base F T g _
    have hscl : action F T g u = u * (scaleFactor F T m ℓ hℓ g)^2 := by
      unfold u scaleFactor reduce
      rw [action_residue, ← map_pow, ← map_mul]
      apply congrArg (residueMap T)
      apply Subtype.ext
      change g ((ι (ϖ:F))^h / ℓ^2) = (ι (ϖ:F))^h / ℓ^2 * (ℓ / g ℓ)^2
      rw [map_div₀, map_pow, map_pow, g.commutes]
      field_simp
    rw [planeAction_apply, map_add, hc, map_mul, map_pow, hscl, mul_pow]
    ring

end GL3LLC.BoundaryOcticPlane

/-
Coverage of references/GL3_local.tex, lines 2486–3742.
The conductor exponent of a ramified multiplicative character is Swan + 1.
The additive conductor −1 denotes triviality starting at lattice 1.
Cubic parameters are transported together with their simple characters.
The choice of a uniformizer identifies a graded piece with the residue field.

L2489 | proved | GL3LLC.CubicParameter.mixed_strict, GL3LLC.CubicParameter.ChosenCorrection, GL3LLC.CubicComparison.Matches | Starting with the occurring adapted character, keep it and w, realize the compact model and induce ξκ with discriminant twist. The choice is trivial for m > 3w. Matches includes wild irreducibility, Swan m, the scalar determinant and all twists at every s.
L2501 | proved | GL3LLC.CubicDifferent.cubic_different_norm_depth | For any totally ramified cubic and any uniformizer, the different bound is w ≤ 3e and the norm divided by the cube has unit depth at least w.
L2511 | proved | GL3LLC.CubicParameter.exists_corrector_weak, GL3LLC.StrictCubicKappa.exists_uniform_correction, GL3LLC.StrictCubicKappa.Canonical, GL3LLC.StrictCubicKappa.Canonical.unique, GL3LLC.CorrectionJets.teichScaledCoefficient_three_unique, GL3LLC.CubicParameter.correction_jet_zero, GL3LLC.StationaryCanonicalCharacterNormalization.canonicalBaseJetAtRadius_zero_eq_one, GL3LLC.CubicParameter.correction_top_value, GL3LLC.CubicParameter.correction_conductor, GL3LLC.CubicParameter.correction_normalizations, GL3LLC.CubicParameter.correction_base_unit | Both precision bounds and the unique jets with W₀ = 1 and derivative D₀ enter the finite residue construction. It gives a lift-independent continuous character with exact Swan 3w−m, the stated leading value and normalizations, trivial on principal base units including equality and on the whole base in the strict range.
L2571 | proved | GL3LLC.FormalResidue.formal_cubic_residue | The cube of the logarithmic residue equals the principal-part pairing over an arbitrary field of characteristic three, for integer m prime to three.
L2607 | proved | GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa, GL3LLC.StationaryZeroCoefficient.zero_coefficient_stationary_identity, GL3LLC.CubicParameter.boundary_stationary_phase | The norm dual and its exact phase use the actual correction on the principal factor in both depth ranges, including m = 2w. Zero coefficient uses q = 0. The identity itself is independent of χ.
L2670 | variant | GL3LLC.CubicParameter.correction_stability_of_normalizes, GL3LLC.CubicParameter.correction_stability, GL3LLC.StrictLayerTransfer.transfer_sum, GL3LLC.CubicParameter.corrector_agreement | Both embeddings are arbitrary in Iwahori chain coordinates. Order preservation by β and the matrix congruence force radical compatibility for both. Transfer and Hensel normalization give the same leading a, then digit comparison in the common Iwahori quotient proves equality for every polynomial of degree at most two. Depth at the second evaluation follows from the first.
L2706 | proved | GL3LLC.CubicParameter.corrected_normal_form, GL3LLC.CubicParameter.strict_normal_form, GL3LLC.CubicParameter.model_scalar_action | Descending correction of successive layers preserves the occurring character and w, obtains the quadratic identity from j_min, and gives the adapted compact model, Swan m−w and scalar restriction.
L2765 | variant | GL3LLC.MinimalCubicDerivative.ord_derivative | For a separable totally ramified cubic, trace duality computes the derivative order w−2m directly in place of the discriminant of a rescaled basis.
L2775 | variant | GL3LLC.CubicParameter.mixed_depressed, GL3LLC.CubicParameter.pure_companion_not_adapted | The companion keeps A of order −m, gives the translated norm, pure Swan bound and equality-case second coefficient and Swan. Distinct derivative orders give coefficient bounds. At equality the squared perturbation trace proves the failure of adaptedness of the pure companion at L2826.
L2837 | proved | GL3LLC.CubicParameter.mixed_boundary, GL3LLC.CubicParameter.boundary_weil_formulas, GL3LLC.CubicParameter.boundary_stationary_cancel, GL3LLC.LocalWeil.permuted_of_induced | For m = 2h, h < 3e and any quartic root, including s₀ = 0, cancellation on the principal factor gives the discriminant-twisted induced match for every twist. Induced lines give imprimitivity.
L2865 | variant | GL3LLC.CubicParameter.boundary_original_conductor, GL3LLC.CubicParameter.boundary_parameter, GL3LLC.CubicParameter.normalize_change, GL3LLC.CubicParameter.boundary_derivative_residue, GL3LLC.CubicParameter.boundary_ratio_derivative, GL3LLC.CubicParameter.correction_top_value, GL3LLC.CubicParameter.boundary_norm_correction_value, GL3LLC.StrictBetaNormalization.principal_root, GL3LLC.Fourier.principal_pow_bijective | Both original conductor cases, the same simple character at depth −h, normalized γ₁, w = h, r₁ = aD₀² and the correction of Swan h are accounted for. The construction normalizes γ₁ first and matches the old uniformizer to it. A prescribed old digit is also transported by normalize_change. Trace duality yields the derivative digit and the order-three correction gives the norm phase.
L2935 | variant | GL3LLC.CubicParameter.boundary_initial_character, GL3LLC.CubicParameter.BoundaryInduction, GL3LLC.CubicParameter.corrected_not_adapted, GL3LLC.BoundaryConstruction.boundaryQuartic_normalized_root, GL3LLC.BoundaryQuarticResidues.ratio, GL3LLC.BoundaryQuarticResidues.difference, GL3LLC.CubicParameter.boundary_cube_character | The base, principal and generator values determine χ₁ uniquely. Its linear phase, Swan h, wild irreducibility, determinant, induced Swan and the cube identity follow. The normalized quartic, both ratio identities and the original cube phase cover L2973–2986. Exact nontriviality of the correction at depth h also rules out adaptedness at γ₁.
L3014 | variant | GL3LLC.CubicParameter.boundary_normalized_character, GL3LLC.CubicParameter.boundary_descent, GL3LLC.CubicParameter.boundary_different_stability, GL3LLC.CubicParameter.second_difference, GL3LLC.CubicParameter.boundary_norm_scalar, GL3LLC.CubicParameter.normalized_lift | Successive adjustment preserves the character, second coefficient modulo depth 1−h, norm order, trace bound and different. The final quadratic range starts at ceil(h/3). The full character is lifted after descent by a general cube-compatibility lemma, with the trace phase on γ and the required Swan and induced invariants.
L3116 | proved | GL3LLC.CubicParameter.boundary_full_character | The cross-multiplied comparison of both character and norm values includes the trace scalar and the appropriate principal factor. Ordinary half-depth linearization suffices, including c = 0.
L3202 | variant | GL3LLC.LocalWeil.cyclic_equality_high, GL3LLC.LocalWeil.high_twist_descent, GL3LLC.LocalWeil.restriction_square, GL3LLC.CubicParameter.high_automorphic_at, GL3LLC.CubicParameter.high_automorphic | For 2d > m both formulas hold at all s with an ordinary linearizing coefficient of order −d. Squaring the tame restriction relation removes the quadratic ambiguity before applying the three-primary congruence, avoiding the separate refined-class test.
L3278 | variant | GL3LLC.CyclicCubicQuotient.second_unramified, GL3LLC.CyclicCubicQuotient.second_uniformizer, GL3LLC.CyclicCubicQuotient.quotient_conductor, GL3LLC.CyclicCubicQuotient.quotient_cube, GL3LLC.LocalWeil.cyclic_nine | The second quotient is unramified with the prescribed uniformizer value for any lift of the digit. When trivial, two independent self-twists and the dimension bound give nine without a projective matrix calculation.
L3313 | variant | GL3LLC.BoundaryQuarticFrobenius.factorization, GL3LLC.BoundaryArtinSchreier.rootEquiv, GL3LLC.CubicParameter.cyclic_second_phase, GL3LLC.CubicParameter.boundary_quartic_frobenius | A relation between opposite root differences excludes a Frobenius four-cycle in place of discriminant parity. This gives two irreducible quadratics, the Artin–Schreier correspondence over any root field and the second quotient value Ψ(hr₁) in the cyclic case.
L3364 | variant | GL3LLC.CubicParameter.source_self_twist_bound, GL3LLC.CubicParameter.self_twist_unit_identity, GL3LLC.CubicParameter.self_twist_exact, GL3LLC.CubicParameter.self_twist_leading, GL3LLC.CubicParameter.depressed_norm_quadratic | For either coefficient case and residue scalar of square one, every nonidentity twist has Swan b, with a unique determining digit solving the degree-nine equation. The unit identity and exact quadratic norm are explicit. A rank-one translation calculation combines the trace terms before bounding the number of shifts by nine.
L3457 | variant | GL3LLC.BoundaryOctic.boundary_tame_splitting, GL3LLC.BoundaryOcticPlane.projective, GL3LLC.BoundaryOcticPlane.base_projective, GL3LLC.BoundaryOcticPlane.planeAction_injective, GL3LLC.BoundaryOcticPairing.planeAction_det | The actual octic splitting field is tame Galois of two-power degree at most eight and 4 divides em. Its graded roots form a plane and squared digits identify lines equivariantly with the original four quartic roots. The pure case uses a quadratic tower. Signed root ratios and Frobenius determine the cyclic quartic and its ramification parity in the nonzero rootless case.
L3495 | proved | GL3LLC.BoundaryCompositum.exists_compositum, GL3LLC.CubicParameter.boundary_norm_pullback, GL3LLC.BoundaryTraceResidue.trace_character, GL3LLC.BoundaryTraceNormalization.exists_normalized, GL3LLC.TameHighNorm.coefficient_bound, GL3LLC.BoundaryPrimedQuartic.primed_ratio, GL3LLC.CubicParameter.scale_match | A field compositum supports both adapted presentations of the same norm-pulled character and model with scaled Swan and central character. Trace residue is the index and rescaling normalizes it. The homogeneous norm estimate holds for arbitrary finite separable extensions.
L3536 | variant | GL3LLC.BoundaryTameBase.cyclic_twists, GL3LLC.BoundaryPrimedQuartic.primed_root_square, GL3LLC.BoundaryPrimedQuartic.primed_splits, GL3LLC.CubicParameter.matched_twist_digits, GL3LLC.CubicParameter.cyclic_match, GL3LLC.CubicParameter.boundary_galois, GL3LLC.CubicParameter.boundary_extension, GL3LLC.BoundaryProjectiveTwist.leading_form | Each primed root gives the square condition. Splitting the remaining quadratic factor over the cubic by Hensel replaces the full cubic discriminant expansion. Break b, inducing Swan 2b, all twists and equality of both nine-element groups follow. The trace-character digits give the stated Galois-equivariant nondegenerate alternating form over the prime field.
L3591 | variant | GL3LLC.BoundaryTameBase.linear_invariance, GL3LLC.BoundaryTameBase.automorphic_invariant, GL3LLC.SelfTwist.exists_projective_twist, GL3LLC.BoundaryProjectiveTwist.pairing_invariant, GL3LLC.CubicComparison.projective_rigidity, GL3LLC.CubicParameter.boundary_extension, GL3LLC.LocalWeil.tame_extension_swan | Determinant-one actions preserve the commutator form. A common eigenvector on the endomorphism space yields the projective twist. Invariance of the twisted automorphic factors replaces the paper’s appeal to invariance of the model. Rigidity gives linear invariance and an extension of the prescribed determinant, wild irreducibility and Swan m.
L3628 | variant | GL3LLC.CubicParameter.tame_descent, GL3LLC.CubicParameter.norm_descent, GL3LLC.CubicParameter.primary_ratio, GL3LLC.TameQuadraticPullback.linearizes, GL3LLC.LocalWeil.restriction_fourth, GL3LLC.CubicParameter.match_class, GL3LLC.LocalWeil.descend_class | Both pure parities, including the even rooted overlap, and the nonzero rootless case use a single extension for every twist. The norm of β+c gives the inverse refined class by tame testing and descent. The fourth-power restriction identity and three-primary ratio argument work at all depths, so the high-twist identity is proved separately.
L3709 | variant | GL3LLC.BoundaryPrimitive.primitive, GL3LLC.BoundaryOcticPlane.base_projective, GL3LLC.SelfTwist.invariant_line_of_permuted, GL3LLC.BoundaryNoStableLine.plane_no_stable_line, GL3LLC.LocalWeil.permuted_of_induced | A permuted decomposition would force a stable line. The faithful order-four determinant-one action excludes it in the nonzero rootless case, independently of counting quartic orbits. Cubic induction supplies the permuted lines in the strict and rooted cases.
L3725 | variant | GL3LLC.CubicParameter.mixed_reduction, GL3LLC.CubicParameter.mixed_matching, GL3LLC.CubicParameter.mixed_all_minimal | For every positive Swan prime to three in mixed characteristic, the construction gives a three-dimensional wild-irreducible match. The even rooted overlap with s₀ = 0 can use direct induction while the displayed manuscript proof chooses descent.
L3736 | remark | GL3LLC.CloseFields.small_conductor_comparison, GL3LLC.CloseFields.Proximity.inverse_match, GL3LLC.RankThree.equal_positive | At 2m < 3e the pointed Laurent-series proximity of level floor(2m/3)+1 transports the automorphic type. Equal-characteristic matching followed by inverse Weil transport preserves every character twist.
-/
