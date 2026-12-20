import GL3LLC.Main
import GL3LLC.ManuscriptCenteredBlocks
import GL3LLC.ManuscriptWeilTransport

/-!
# The introduction, Part IV and the close-fields appendix

The numbered rows below refer to the frozen manuscript in references/GL3_local.tex.
The additional corollaries here leave the original constructions unchanged.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- L3895, with the restriction to positive Swan prime to three removed.
A single restricted bijection realizes the graph for all additive characters. -/
theorem swan_slice_correspondence (m : ℕ) :
    ∃! g : {a : AutoClass F // a.swan = m} ≃ {r : WeilClass F // r.swan = m},
      ∀ ψ a r, StandardMatch ψ a.val r.val ↔ g a = r := by
  obtain ⟨e, he, _⟩ := supercuspidal F
  have hs (a : AutoClass F) : (e a).swan = a.swan := by
    simpa using he.twisted_swan a 1
  let g := Equiv.subtypeEquiv (p := fun a : AutoClass F => a.swan = m)
    (q := fun r : WeilClass F => r.swan = m) e (fun a => by rw [hs])
  refine ⟨g, ?_, ?_⟩
  · intro ψ a r
    rw [he.1, Subtype.ext_iff]
    rfl
  · intro f hf
    obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
    exact Equiv.ext fun a => (hf ψ a (g a)).mp ((he.1 ψ a _).mpr rfl)

end GL3LLC.RankThree

namespace GL3LLC.Full

open LocalWeil

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- L4036, rank one. The source consists of smooth Weil characters before
the identification with quasi-characters used in the segment data. -/
theorem rank_one_reciprocity :
    ∃ e : ContinuousQuasiChar F ≃ {φ : W F →* ℂˣ // smoothChar F φ},
      (∀ χ, (e χ).val = lift F χ) ∧
      (∀ χ ν, (e (χ * ν)).val = (e χ).val * lift F ν) ∧
      ∀ χ ν (Φ : W F), degree F Φ = 1 → ∀ (ψ : LocalAddCharData F) (s : ℂ),
        (special χ 0).det = χ ∧
        ((special χ 0).twist ν).Isomorphic (special (χ * ν) 0) ∧
        (special (χ * ν) 0).standardL Φ s = characterL (χ * ν) (recMap F Φ) s ∧
        (special (χ * ν) 0).eps Φ ψ s = characterEps (χ * ν) ψ s := by
  let f (χ : ContinuousQuasiChar F) : {φ : W F →* ℂˣ // smoothChar F φ} :=
    ⟨lift F χ,smooth_lift F χ⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => lift_injective F (congrArg Subtype.val h),?_⟩
    intro φ
    obtain ⟨χ,hχ⟩ := ((reciprocity F).2 φ.val).mp φ.property
    exact ⟨χ,Subtype.ext hχ⟩
  refine ⟨Equiv.ofBijective f bij,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro χ ν Φ hΦ ψ s
  refine ⟨by simp, special_twist χ 0 ν,?_,?_⟩
  · simpa using special_standardL (χ * ν) 0 Φ hΦ s
  · exact (special_eps (χ * ν) 0 Φ hΦ ψ s).trans (segmentEps_zero _ _ _ _)

end GL3LLC.Full

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet IwahoriUnits Section17Supercuspidal IwahoriNormalizer
  VectorInduction CompactLineCriterion FiniteIrreducible CubicResidueData RankThree

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n m : ℕ} {C : Proximity F L n}
  {π : Fˣ} {hπ : ord F (π:F) = 1} {a : AutoClass F} {b b' : AutoClass L}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Λ : Representation ℂ (K F) V} {Δ : Representation ℂ (K F) W}

/-- L4172 starts with arbitrary paired inducing actions. Read the Swan conductor
off a regular eigenvector, without imposing a central normalization. -/
theorem RegularInducingType.swan (h : RegularInducingType π hπ m a Λ) :
    a.swan = m := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨e⟩ := (isInduced_iff_equiv _).mp (h.induced A rfl)
  obtain ⟨hm,θ,ht,d,v,hv,he⟩ := h.regular
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  letI := residueFieldFintype F
  obtain ⟨c,hc⟩ := linearChar_change (basePsi F ψ hψ) (basePsi_ne_one F ψ hψ) θ ht
  rw [A.swan_cls ψ hψ]
  let w := includeOne (K F) Λ v
  have hw : w ≠ 0 := (map_ne_zero_iff _ (includeOne_injective _ _)).mpr hv
  refine swan_of_regular π hπ ψ hψ _ A.superc m hm (fun i => c * d i)
    (e.symm.toLinearEquiv w) ((map_ne_zero_iff _ e.symm.toLinearEquiv.injective).mpr hw) ?_
  intro x
  have ha := he x
  rw [gradedChar, hc] at ha
  have hx : rep (K F) Λ x.val w =
      (gradedChar π hπ (m:ℤ) (by omega) (basePsi F ψ hψ) (fun i => c * d i) x : ℂ) • w := by
    unfold w
    rw [← map_smul]
    exact (includeOne_comm (K F) Λ ⟨x.val,U_le_K F _ _ x.property⟩ v).symm.trans
      (congrArg (includeOne (K F) Λ) ha)
  exact (e.symm.toIntertwiningMap.isIntertwining _ _ x.val w).symm.trans
    ((congrArg e.symm.toLinearEquiv hx).trans (map_smul _ _ _))

set_option maxHeartbeats 700000 in
/-- The regular type of a given class is unique even before fixing its central value. -/
theorem RegularInducingType.unique [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (h : RegularInducingType π hπ m a Λ) (h' : RegularInducingType π hπ m a Δ)
    (hp : ¬ 3 ∣ m) : Nonempty (Representation.Equiv Λ Δ) := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  obtain ⟨e⟩ := (isInduced_iff_equiv _).mp (h.induced A rfl)
  obtain ⟨f⟩ := (isInduced_iff_equiv _).mp (h'.induced A rfl)
  letI := PlaneEigenvector.nontrivial_of_irreducible _ h.irr
  letI := h.irr
  letI := h'.irr
  obtain ⟨g,hg⟩ := intertwines_of_equiv _ _ _ (e.symm.trans f)
  refine equiv_of_intertwines _ _ _ g ?_ hg
  obtain ⟨hm,θ,ht,d,v,hv,he⟩ := h.regular
  obtain ⟨T,hT,hinter⟩ := hg
  obtain ⟨k,hk⟩ := exists_translate _ h.irr T hT v hv
  apply ((K F).mul_mem_cancel_right k.property).mp
  have hp' : ¬ (3:ℤ) ∣ (m:ℤ) := by exact_mod_cast hp
  apply regular_mem_K π hπ (m:ℤ) (by exact_mod_cast hm) hp' θ ht d
  intro x hx
  let u : K F := ⟨x.val,U_le_K F _ _ x.property⟩
  let j := k * u * k⁻¹
  have hj : g*j.val*g⁻¹ ∈ U F ((m:ℤ)+1) (by positivity) := by
    simpa only [j,u,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_rev] using hx
  have htj := hinter j (U_le_K F _ _ hj) (Λ k v)
  rw [h'.deep _ hj,← Module.End.mul_apply,← map_mul,
    show j * k = k * u by simp [j],map_mul,Module.End.mul_apply] at htj
  have hu : Λ u v = (gradedChar π hπ (m:ℤ) (by omega) θ d x : ℂ) • v := he x
  rw [hu,map_smul,map_smul] at htj
  apply Units.ext
  exact smul_left_injective ℂ hk (htj.trans (one_smul ℂ _).symm)

/-- A change of basis intertwining the left actions also intertwines the
right ones, because every right normalizer element has a partner. -/
theorem TypeTransfer.unique (h : C.TypeTransfer m a b) (h' : C.TypeTransfer m a b')
    (hn : 0 < n) (hp : ¬ 3 ∣ m) : b = b' := by
  obtain ⟨V,_,_,_,Λ,Λ₀,ha,hb,he⟩ := h
  obtain ⟨W,_,_,_,Δ,Δ₀,ha',hb',he'⟩ := h'
  obtain ⟨i⟩ := ha.unique ha' hp
  have hi : Nonempty (Representation.Equiv Λ₀ Δ₀) := by
    refine ⟨Representation.Equiv.mk i.toLinearEquiv ?_⟩
    intro k
    obtain ⟨g,hg⟩ := Paired.total C.symm hn k
    have hk : C.Paired g k := hg.symm
    apply LinearMap.ext
    intro v
    change i.toLinearEquiv (Λ₀ k v) = Δ₀ k (i.toLinearEquiv v)
    rw [he g k hk,he' g k hk]
    exact i.toIntertwiningMap.isIntertwining _ _ g v
  obtain ⟨B,rfl⟩ := Auto.cls_surjective b
  obtain ⟨B',rfl⟩ := Auto.cls_surjective b'
  obtain ⟨e⟩ := (isInduced_iff_equiv _).mp (hb.induced B rfl)
  obtain ⟨f⟩ := (isInduced_iff_equiv _).mp (hb'.induced B' rfl)
  exact (Auto.cls_eq_iff _ _).mpr ⟨e.trans ((transferEquiv hi.some).trans f.symm)⟩

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3]

/-- L4172 for every pair of regular compact inductions related by the fixed
pointed triple. The factor comparison includes all central values and all
corresponding twists of Swan conductor less than n, at every complex s. -/
theorem TypeTransfer.factors (h : C.TypeTransfer m a b) (hlim : m < 3*n)
    (hp : ¬ 3 ∣ m) : a.swan = m ∧ b.swan = m ∧ C.AutoFactors a b := by
  have ha : a.swan = m := by
    obtain ⟨_,_,_,_,_,_,h₁,_⟩ := h
    exact h₁.swan
  obtain ⟨b',hb',hf,h'⟩ := C.finite_type_transport m hlim hp a ha
  rw [h.unique h' (by omega) hp]
  exact ⟨ha,hb',hf⟩

/-- L4230 for a specified pair of inducing types and a specified Deligne
equivalence. The bound includes the sharp level from the manuscript. -/
theorem TypeTransfer.comparison (h : C.TypeTransfer m a b) (hlim : 2*m < 3*n)
    (hp : ¬ 3 ∣ m) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilClass L) (hr : Match φ b r) :
    ∃ hw : r.swan < 3*n, Match ψ a (e.symm ⟨r,hw⟩).val := by
  obtain ⟨ha,hb,hf⟩ := h.factors (by omega) hp
  exact C.inverse_match a b (by rwa [ha]) (by rwa [ha]) (hb.trans ha.symm)
    hf e he ψ φ hψ hφ hadd r hr

omit [CharP (ResidueField F) 3] [CharP (ResidueField L) 3] in
theorem TypeTransfer.reverse (h : C.TypeTransfer m a b) : C.symm.TypeTransfer m b a := by
  obtain ⟨V,av,mv,fv,Λ,Λ₀,ha,hb,he⟩ := h
  exact ⟨V,av,mv,fv,Λ₀,Λ,hb,ha,fun k g hk v => (he g k hk.symm v).symm⟩

/-- L4172 without passing to equivalence classes modulo unramified twists.
This also shows that no choice made to normalize a type affects the inverse. -/
theorem paired_induction_bijection (C : Proximity F L n) (hlim : m < 3*n) (hp : ¬ 3 ∣ m) :
    ∃ e : {a : AutoClass F // a.swan = m} ≃ {b : AutoClass L // b.swan = m},
      ∀ a b, (C.TypeTransfer m a.val b.val ↔ e a = b) ∧
        (e a = b → C.AutoFactors a.val b.val) := by
  have hn : 0 < n := by omega
  have hex (x : {a : AutoClass F // a.swan = m}) :
      ∃ y : {b : AutoClass L // b.swan = m}, C.TypeTransfer m x.val y.val := by
    obtain ⟨y,hy,_,h⟩ := C.finite_type_transport m hlim hp x.val x.property
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using hex
  have hi : Function.Injective f := by
    intro x y h
    have ht := (hf x).reverse
    rw [h] at ht
    exact Subtype.ext (ht.unique (hf y).reverse hn hp)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,_,ht⟩ := C.symm.finite_type_transport m hlim hp y.val y.property
    exact ⟨⟨x,hx⟩, Subtype.ext ((hf ⟨x,hx⟩).unique ht.reverse hn hp)⟩
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun x y => ?_⟩
  change (C.TypeTransfer m x.val y.val ↔ f x = y) ∧ (f x = y → C.AutoFactors x.val y.val)
  refine ⟨⟨fun ht => Subtype.ext ((hf x).unique ht hn hp),?_⟩,?_⟩
  · rintro rfl
    exact hf x
  · rintro rfl
    exact ((hf x).factors hlim hp).2.2

omit [CharP (ResidueField F) 3] [CharP (ResidueField L) 3] in
/-- L4161 for every twisting character in the window. -/
theorem transport_character (C : Proximity F L n) (hn : 0 < n)
    (ν : ContinuousQuasiChar F) (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n) :
    ∃! η : ContinuousQuasiChar L, C.Compatible ν η ∧ ν C.leftUnit = η C.rightUnit ∧
      (canonicalLocalQuasiCharData L η).conductor = (canonicalLocalQuasiCharData F ν).conductor := by
  obtain ⟨η,he,h⟩ := C.exists_compatible hn ν hν
  exact ⟨η,⟨h,h _ _ C.rel_uniformizer,he⟩,fun _ h' => C.compatible_unique hn h'.1 h⟩

omit [CharP (ResidueField F) 3] [CharP (ResidueField L) 3] in
/-- L4161, the standard factors in the rank-three irreducible window.
The choices of Frobenius lifts in the two L-factors may be unrelated. -/
theorem Transport.local_factors {e : WeilWindow F n ≃ WeilWindow L n} (he : C.Transport e)
    (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
    (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
    (r : WeilWindow F n) (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar L)
    (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ n)
    (hη : (canonicalLocalQuasiCharData L η).conductor ≤ n) (ht : C.Compatible ν η)
    (Φ : LocalWeil.W F) (Φ' : LocalWeil.W L) (s : ℂ) :
    (r.val.twist ν).standardL Φ s = ((e r).val.twist η).standardL Φ' s ∧
      (r.val.twist ν).eps ψ s = ((e r).val.twist η).eps φ s := by
  refine ⟨?_,he.2.2 ψ φ hψ hφ hadd r ν η hν hη ht s⟩
  rw [WeilClass.standardL_twist,WeilClass.standardL_twist]

end GL3LLC.CloseFields.Proximity

/-
L77 | proved | GL3LLC.RankThree.supercuspidal, GL3LLC.RankThree.Correspondence, GL3LLC.RankThree.Match, GL3LLC.RankThree.StandardMatch, GL3LLC.RankThree.additive_independence, GL3LLC.RankThree.Correspondence.twisted_factors | One equivalence for all nontrivial additive characters, with the matching graph and every twist. See L3745 for the construction and the cases in Table 1.
L3745 | variant | GL3LLC.RankThree.supercuspidal, GL3LLC.RankThree.equal_bounded, GL3LLC.RankThree.equal_positive, GL3LLC.RankThree.match_of_bounded_twists, GL3LLC.RankThree.correspondence_of_counts, GL3LLC.RankThree.Correspondence.equal_image, GL3LLC.RankThree.Correspondence.equal_untwist, GL3LLC.RankThree.Correspondence.mixed_minimal, GL3LLC.RankThree.Correspondence.mixed_untwist, GL3LLC.RankThree.Correspondence.unramified_cubic, GL3LLC.RankThree.Correspondence.rectified_pair, GL3LLC.RankThree.Correspondence.cubic_independent, GL3LLC.RankThree.Correspondence.untwist_independent | In characteristic three the main existence proof transports bounded twists by close fields and takes a common match in a finite normalized set. The paper constructs it directly by Fourier transformation. Lean also identifies the actual Fourier image on every adapted presentation. The mixed, unramified and essentially tame descriptions and choice independence are separate theorems.
L3773 | proved | GL3LLC.GeneralIwahori.functional_equation, GL3LLC.GodementJacquet.functional_equation, GL3LLC.GeneralIwahori.fixed_bound, GL3LLC.GeneralIwahori.shift_unit, GL3LLC.GeneralIwahori.phase_equality | Both conclusions for arbitrary n > 1. The lattice hypothesis implies invertibility. The second proof uses the assumed eigenvector directly, so the extra inequality 2N ≥ m+1 is unnecessary.
L3810 | variant | GL3LLC.IwahoriNormalizer.regularEquiv, GL3LLC.IwahoriNormalizer.regularInduction_iff, GL3LLC.IwahoriNormalizer.regular_mem_K, GL3LLC.IwahoriNormalizer.regular_dimension, GL3LLC.IwahoriNormalizer.automorphic_normalized_count | Intertwining forces the normalizer by affine Bruhat reduction and testing three matrix entries. The paper uses the trace-dual intersection and the common cubic element. Both count the regular blocks by dimension squared and give 3(q−1)²q^(m−1).
L3857 | variant | GL3LLC.RankThree.weil_normalized_count, GL3LLC.RankThree.mixed_normalizedWeil_count, GL3LLC.RankThree.equal_normalizedWeil_count, GL3LLC.Fourier.fourier_normalized_count | The mixed numerical equality and regular count give the formula. There are two proofs in characteristic three, Deligne transport of the normalized Weil set and, as in the paper, Fourier orbits and tame inductions.
L3895 | proved | GL3LLC.RankThree.prime_correspondence, GL3LLC.RankThree.swan_slice_correspondence | The normalized count and converse argument enters the main assembly. The separate corollary restricts the resulting graph to any Swan value, discharging all count, existence and finiteness premises at the manuscript interface.
L3903 | proved | GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist, GL3LLC.RankThree.AutoClass.lower, GL3LLC.RankThree.Correspondence.lower | The numerical exception is precisely the unramified-cubic family. Minimize the conductor and cancel its top scalar layer by a determinant twist.
L3914 | variant | GL3LLC.LocalWeil.wild_rank_one, GL3LLC.LocalWeil.wild_lowering, GL3LLC.LocalWeil.weil_conductor_lowering, GL3LLC.RankThree.WeilClass.lower | A tame extension of two-power degree fixes a nontrivial self-twist on wild inertia in both the primitive and imprimitive cases. Its kernel gives cyclic induction. The paper first separates the two cases. Both descend a cancelling character.
L4000 | variant | GL3LLC.Full.GeneralBlocks.centered_blocks, GL3LLC.Full.GeneralBlocks.Realizes.dim, GL3LLC.Full.chains_equiv_of_rank_eq, GL3LLC.Full.block_theorem, GL3LLC.Full.blocks_spec | All nonzero dimensions. Lean takes the classical uncentered decomposition and uniqueness, then proves the change to centered weights and cancellation of the twist on intertwiners. The paper constructs homogeneous Jordan chains. Their rank inversion is also proved. The main bijection retains the original dimension-three specialization.
L4036 | proved | GL3LLC.Full.rank_one_reciprocity, GL3LLC.Full.segmentMap, GL3LLC.Full.segmentMap_eps, GL3LLC.Full.segmentMap_standardL, GL3LLC.RankTwo.twisted_factors, GL3LLC.Full.ll₃_spec, GL3LLC.Full.ll₃_match, GL3LLC.Full.ll₃_twist, GL3LLC.Full.ll₃_scalar, GL3LLC.RankThree.Correspondence.twisted_factors | Rank one uses the same character on both sides under reciprocity. Rank two uses the classical correspondence. Rank three uses the inverse of L3745. The scalar and standard factors are compatible with every twist.
L4072 | cited | GL3LLC.Full.classification, GL3LLC.Full.quotient_iff, GL3LLC.Full.quotient_unique, GL3LLC.Full.J | The classical Langlands classification is used for total dimension three. Ordered lists with the same multiset give the same irreducible quotient. The unused arbitrary-rank classification remains external.
L4080 | proved | GL3LLC.Full.full_GL3_correspondence, GL3LLC.Full.prescribed_iff, GL3LLC.Full.LL_twisted_factors, GL3LLC.Full.Parameter.standardL, GL3LLC.Full.Parameter.eps, GL3LLC.Full.LL_twist, GL3LLC.Full.LL_scalar, GL3LLC.Full.LL_supercuspidal_iff | All Frobenius-semisimple three-dimensional parameters. The prescription quantifies over every decomposition and decreasing ordering, and uniqueness is relative to that prescription. The same map works for all twists and additive characters.
L4130 | remark | GL3LLC.Full.LL_nonsupercuspidal, GL3LLC.Full.determinant_and_steinberg | Four nonsupercuspidal shapes. Lean also proves the determinant example by principal-series duality and distinguishes the Steinberg twist by monodromy.
L4161 | cited | GL3LLC.CloseFields.Proximity.moduleIso_unique, GL3LLC.CloseFields.Proximity.exists_compatibleAdd, GL3LLC.CloseFields.Proximity.transport_character, GL3LLC.CloseFields.Proximity.exists_transport, GL3LLC.CloseFields.Proximity.Transport.local_factors, GL3LLC.CloseFields.WeilTransport.all_ranks, GL3LLC.CloseFields.WeilTransport.Paired.unique, GL3LLC.CloseFields.WeilTransport.Paired.invariants | Additive extension and unique character transport are proved for a pointed triple. In arbitrary rank Deligne supplies the quotient graph, pullback and epsilon equality. Lean proves uniqueness, determinant preservation, Frobenius compatibility on the whole space and inertia invariants, and equality of L-factors. The main application uses the irreducible rank-three window Sw < 3ℓ.
L4172 | proved | GL3LLC.CloseFields.Proximity.regularClassEquiv, GL3LLC.CloseFields.Proximity.finite_type_transport, GL3LLC.CloseFields.Proximity.induction_epsilon, GL3LLC.CloseFields.Proximity.TypeTransfer.factors, GL3LLC.CloseFields.Proximity.paired_induction_bijection | Every paired regular compact induction at m < 3ℓ, without a central normalization. The finite sum compares each summand. Uniqueness of the type extends this to any given pair and proves bijectivity, with equal scalars and all twists of Swan below ℓ.
L4230 | proved | GL3LLC.CloseFields.sharp_bounds, GL3LLC.CloseFields.Proximity.TypeTransfer.comparison, GL3LLC.CloseFields.Proximity.inverse_match, GL3LLC.CloseFields.small_conductor_comparison | For a fixed type transfer, Deligne equivalence and matching parameter, the result covers all twists by splitting at 3d = 2m. The sharp application constructs the pointed transfer at floor(2m/3)+1 under 2m < 3e.
-/
