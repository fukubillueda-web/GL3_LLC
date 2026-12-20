import GL3LLC.Main

open LanglandsFirstMainLemma

namespace GL3LLC.ManuscriptLocalAudit

open LocalWeil MonomialInduction CubicInductionConstant ArtinTraceCharacter
open EpsilonPower StationaryQuadraticConductor

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-
GL3_local.tex, lines 153–1202. The rows refer to the source with the
checksum in MANUSCRIPT_VERSION.md. “cited” identifies a classical input,
with its exact specialization indicated where the paper recalls a broader
theorem. Other rows describe the argument over those inputs. Here c(ψ)
is −ψ.conductor. InverseClass uses the representative A of the inverse refined Swan
class. Its inverse A⁻¹ represents the class
at which the paper evaluates tame characters. Smooth representations
are finite dimensional over ℂ throughout the Weil side.

L199 | variant | GL3LLC.LocalWeil.determinant_induced, GL3LLC.LocalWeil.epsilon_vector_induced, GL3LLC.ManuscriptLocalAudit.trace_different, GL3LLC.ManuscriptLocalAudit.artin_vector_induced, GL3LLC.Full.artin_sum, GL3LLC.ManuscriptLocalAudit.virtual_induction, GL3LLC.ManuscriptLocalAudit.duality, GL3LLC.LocalWeil.lineEpsilon_one_half, GL3LLC.ManuscriptLocalAudit.epsilon_exponent, GL3LLC.RankThree.AutoClass.epsilon_normalized | L186 gives the no-inertia exponent and normalized GL₃ exponent. L201 and L205 use transfer, induction, trace duality and exponent comparison for arbitrary finite separable extensions. Virtual ε is a quotient for a difference of two sums. L214 uses the general inverse formula and additive scaling at −1 in place of extending character duality by induction.
L229 | cited | GL3LLC.ManuscriptLocalAudit.DH81.variation, GL3LLC.ManuscriptLocalAudit.determinant_one, GL3LLC.DeligneHenniart.exists_coefficient, GL3LLC.ManuscriptLocalAudit.DH81.line, GL3LLC.ManuscriptLocalAudit.line_twist | L231 is the quotient for a virtual difference in tensor coordinates. The upper fixed spaces at r and 2r test the strict break gap. DH81 gives the multiplier. Lean constructs the coefficient and removes the higher terms of E(x) for arbitrary residue characteristic and rank.
L249 | variant | GL3LLC.ManuscriptLocalAudit.refined_swan, GL3LLC.ManuscriptLocalAudit.inverse_order, GL3LLC.ManuscriptLocalAudit.inverse_unique, GL3LLC.ManuscriptLocalAudit.inverse_tame, GL3LLC.ManuscriptLocalAudit.inverse_tame_restriction | The DH81 multiplier gives existence directly. Finite duality gives uniqueness modulo principal units, Frobenius gives valuation, and the induced line gives tame restriction. This includes rank zero and residue degrees divisible by p.
L274 | proved | GL3LLC.LocalWeil.single_break, GL3LLC.LocalWeil.determinant_swan_le, GL3LLC.LocalWeil.distinct_break_twist, GL3LLC.RankThree.Match.twist | The break, determinant bound and maximum formula hold in every rank. Common twists reindex the comparison of GL₃ factors.
L289 | cited | GL3LLC.GodementJacquet.local_converse, GL3LLC.ManuscriptLocalAudit.local_converse | Henniart's supercuspidal converse with equal scalar actions for conductor one, transported by scaling to every nontrivial additive character.
L297 | variant | GL3LLC.Fourier.rank_one_finite_formula, GL3LLC.Fourier.finiteGaussSum_norm_sq | L299 for all positive multiplicative conductors and admissible γ. Finite Fourier inversion at one gives the Gauss norm in place of Parseval.
L308 | variant | GL3LLC.DeligneHenniart.exists_coefficient, GL3LLC.StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even, GL3LLC.ManuscriptLocalAudit.stationary_odd, GL3LLC.ManuscriptLocalAudit.inverse_line | Lamprecht in both parities. The odd sum is indexed by arbitrary residue lifts via y=1+δz, v(δ)=⌊m/2⌋. L321 uses the general wild-line formula instead of comparing two stationary sums. It holds at all s.
L341 | variant | GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det | λ=Δ(det Ind 1) for every separable cubic in odd residue characteristic. For S₃ the quadratic trace-zero evaluation uses Fröhlich–Queyrut in place of the explicit stationary sum.
L363 | variant | GL3LLC.ManuscriptLocalAudit.cubic_inverse_order, GL3LLC.ManuscriptLocalAudit.galois_epsilon_congruence | All wild-irreducible cubics, all inverse representatives, normalized ψ. Cubing the fractional-power form of Henniart's congruence as restated by Bushnell–Henniart gives the displayed Gaussian, with g⁹=g.
L390 | proved | GL3LLC.ManuscriptLocalAudit.g_fourth, GL3LLC.CubicSourceUnits.quasiChar_pow, GL3LLC.ManuscriptLocalAudit.cubic_source_congruence | The norm source may be inseparable. Cubing reduces to L363 and the three-primary value of ξ on x³/Nx.
L400 | variant | GL3LLC.ManuscriptLocalAudit.wild_fixes, GL3LLC.ManuscriptLocalAudit.tame_induction_formula, GL3LLC.ManuscriptLocalAudit.tame_restriction, GL3LLC.ManuscriptLocalAudit.lambda_fourth | Restriction to any tame extension at every s, specialized at 1/2. The determinant of the induced line handles the virtual cancellation directly. Permutation duality gives λ⁴=1 even without tameness.
L435 | variant | GL3LLC.LocalWeil.irreducible_inertia, GL3LLC.LocalWeil.no_unramified_self_twist, GL3LLC.LocalWeil.irreducible_wild_of_inertia, GL3LLC.LocalWeil.exists_finite_unramified_twist, GL3LLC.LocalWeil.finite_image_of_finite_determinant | Arbitrary rank. A reducible restriction yields a self-twist via the cyclic quotient. Its order divides the rank and conductor, avoiding Clifford induction over an unramified extension. A scalar Frobenius power gives finite image.
L457 | proved | GL3LLC.SelfTwist.pow_finrank, GL3LLC.SelfTwist.card_le, GL3LLC.SelfTwist.basis, GL3LLC.SelfTwist.exists_nondegenerate_pairing | Any group and irreducible finite-dimensional complex representation. The extremal basis consists of invertible eigenoperators. Their scalar commutators yield a nondegenerate alternating pairing.
L486 | proved | GL3LLC.DeterminantDescent.exists_unique, GL3LLC.DeterminantDescent.descent, GL3LLC.LocalWeil.determinant_descent | A normalized factor set is a coboundary by the coprimality argument. Uniqueness on the given space yields uniqueness up to isomorphism. In the Galois case smoothness of the restriction suffices.
L526 | cited | GL3LLC.RankThree.Admissible, GL3LLC.RankThree.pairWeilEquiv, GL3LLC.RankThree.pairAutoEquiv, GL3LLC.RankThree.BH.naive_scalar | Both degree-three quotient bijections and scalar restriction use the BH05I inputs. With no strict intermediate field the norm conditions reduce to the base field. Non-Galois tame pairs are included.
L545 | variant | GL3LLC.RankThree.AutoClass.tame, GL3LLC.RankThree.WeilClass.tame, GL3LLC.RankThree.prime_to_three_supercuspidal, GL3LLC.RankThree.Pair.rectifier, GL3LLC.RankThree.Correspondence.rectified_pair, GL3LLC.RankThree.StandardMatch.change, GL3LLC.RankThree.standardL_twist | Residue characteristic different from three. The numerical criterion via unramified self-twists is used on both sides of the cited BH correspondence. The graph gives twists, scalars and ε for all additive characters. L571–574 follows from the induced determinant.
L599 | cited | GL3LLC.ClassicalIntertwining.minimal_intertwining, GL3LLC.ClassicalIntertwining.type_space, GL3LLC.AutomorphicCubic.mem_simple_iff, GL3LLC.AutomorphicCubic.even_type_line | L600 and the Heisenberg extension theorem are BK93 §§5.1–5.2 and Bus14 §§9.1–9.3. Lean uses their occurring minimal cubic specialization. The general recursive groups, GLᵣ residue quotient and all β-extensions are not separately encoded.
L618 | cited | GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data, GL3LLC.ClassicalIntertwining.type_space, GL3LLC.ClassicalIntertwining.compact_induction, GL3LLC.AutomorphicCubic.adapted_supercuspidal, GL3LLC.AutomorphicCubic.central_character | The BK93 classification enters via existence of actual simple-type data including conductor, level zero, self-twist count and ramified occurrence. For minimal types the weight space gives compact induction. General data modulo conjugacy and the full level-zero parametrization remain external classical statements.
L631 | variant | GL3LLC.CubicParameter.exists_simple, GL3LLC.CubicParameter.swan_iff, GL3LLC.CubicParameter.minimal_cubic_types, GL3LLC.AutomorphicCubic.adapted_dimension, GL3LLC.ManuscriptLocalAudit.simple_dimension, GL3LLC.AutomorphicCubic.adapted_exists_fixed | For 3∤m, extraction and the converse use actual occurrences, including inseparable fields. Transport of the weight space gives the index formula for the original simple character. The level m+1 vector uses the line model. All presentations up to conjugacy refer to the external classification at L618.
L657 | variant | GL3LLC.LocalWeil.irreducible_induced_iff, GL3LLC.LocalWeil.induced_iso_iff_of_galois, GL3LLC.ManuscriptLocalAudit.cubic_different, GL3LLC.ManuscriptLocalAudit.cubic_induction | Cyclic regularity and the orbit criterion use coset eigenvectors. For totally ramified separable cubics with 2mξ>w and 3∤(mξ+w), direct trace estimates rule out norm pullback without passage to a discriminant extension. Swan mξ+w then gives wild irreducibility.
L676 | variant | GL3LLC.ManuscriptLocalAudit.primitive_rank_one, GL3LLC.LocalWeil.wild_cyclic_conductor | Excluding unramified cubic induction already suffices. The wild self-twist argument gives a two-power Galois base and totally ramified cyclic cubic induction with the stated different formula. It bypasses Koch's projective image and the SL₂ subgroup calculation.
L745 | variant | GL3LLC.InvariantCubicPlane.existsUnique_invariant_line, GL3LLC.InvariantCubicPlane.lagrangian, GL3LLC.IwahoriQuadraticCharacter.phase_mul, GL3LLC.IwahoriQuadraticCharacter.nondegenerate, GL3LLC.PlaneEigenvector.occurs, GL3LLC.AutomorphicCubic.even_type_line | L748 for the even adapted type. Rotation on the scalar quotient identifies the unique line. The matrix pairing, averaging and character independence give occurrence, uniqueness and induction.
L792 | variant | GL3LLC.CubicParameter.ClassicalAdjustment.adapted, GL3LLC.AutomorphicCubic.simple_restriction, GL3LLC.AutomorphicCubic.adapted_exhaustion, GL3LLC.AutomorphicCubic.exists_induction_of_agrees, GL3LLC.AutomorphicCubic.unique_field_character, GL3LLC.AutomorphicCubic.central_character | L725–744 use the cited adjustment and explicit subgroup restrictions. Both directions hold for a fixed adapted simple character, including scalar restriction. Lean uses the weight space and intertwining to prove exhaustion and uniqueness of the field character in this presentation.
L809 | proved | GL3LLC.IwahoriDeterminantPhase.exists_twistCoefficient, GL3LLC.AutomorphicCubic.shift_order, GL3LLC.AutomorphicCubic.automorphic_factors, GL3LLC.AutomorphicCubic.all_automorphic_twists, GL3LLC.AutomorphicCubic.center_eq, GL3LLC.IwahoriVolume.volume, GL3LLC.AutomorphicCubic.odd_value, GL3LLC.AutomorphicCubic.normalized_core_sum, GL3LLC.AutomorphicScalarSum.linear_cube | L801 linearizer and nonvanishing, L811 and L825 low and high formulas at every s for any ordinary coefficient, L853 common prefactor and L863 odd evaluation. The matrix Fourier calculation includes inseparable fields. The conductor is recovered from these two formulas.
L923 | proved | GL3LLC.NormPullbackConstants.norm_trace_baseChange, GL3LLC.NormPullbackConstants.norm_trace_power, GL3LLC.NormPullbackConstants.conceptual, GL3LLC.NormPullbackConstants.epsilon_half | L931 implies L940 by norm and trace in the tower, including inseparable E/F. The algebra applies to arbitrary central values in every rank. The explicit Godement–Jacquet specialization is GL₃.
L962 | variant | GL3LLC.LocalWeil.unramified_orbit, GL3LLC.RankThree.weilEquiv, GL3LLC.RankThree.autoEquiv, GL3LLC.LocalWeil.unramified_rectifier, GL3LLC.RankThree.unramified_cubic_pairing, GL3LLC.RankThree.unramified_all_twists, GL3LLC.RankThree.unramified_graph | The two orbit equivalences, scalar and Swan formulas and L970 for all twists, all s and the three unit L-factors. The automorphic equivalence is composed through the Weil orbit and BH naive map. The unramified rectifier is trivial by coprimality.
L1013 | variant | GL3LLC.CubicQuadraticGauss.G_eq_quadraticChar_mul, GL3LLC.CubicQuadraticGauss.G_one_sq, GL3LLC.CubicQuadraticGauss.G_div_two_cube, GL3LLC.CubicTraceImage.trace_lattice_eq, GL3LLC.StationaryLeadingTrace.character_teichmuller_uniformizer_neg_w, GL3LLC.CubicInductionConstant.langlandsConstant_table, GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian | L1009 uses the actual derivative residue. L1029 includes arbitrary integer S. Lean obtains the quadratic square from the finite phase identity and the exact trace image by a dual generator.
L1061 | proved | GL3LLC.CubicTwistLinearizer.exists_coefficient, GL3LLC.CubicWildDifferent.w_pos, GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript | L1078 and L1083 for every permitted c, including m=2w and tame c=0. The construction gives the norm dual, its bound, zero above d, exact product conductor and Gaussian with phase −q²/(2x) for every admissible denominator.
L1141 | proved | GL3LLC.CubicParameter.ClassicalAdjustment.quadratic, GL3LLC.CubicParameter.deep_normal_form, GL3LLC.AutomorphicCubic.central_character | L1145 starts at the chosen occurring separable simple character with m>3w. The cited BH19Car adjustment preserves that character up to simultaneous change of basis and preserves w. Lean obtains the adapted model, restriction, conductor and scalar action.
L1168 | variant | GL3LLC.CubicComparison.deep, GL3LLC.CubicComparison.Matches, GL3LLC.CubicWeil.deep_weil_formulas, GL3LLC.CubicDeepStationary.exists_deep_central_formulas | L1170 is the assumed quadratic restriction. The resulting discriminant twist has the prescribed determinant and Swan, with equality at every twist and s. Irreducibility is deduced from the conductor calculation for all twists, independently of L657.

L417–430 (eq:GJ) cite Godement–Jacquet, Theorem 3.3. The actual
specializations are GodementJacquet.functional_equation (GL₃, normalized
ψ, the primal and dual determinant shells) and GeneralIwahori.functional_equation
(rank n>1, supercuspidal, the primal shell and a Laurent identity). General
meromorphic continuation outside those test functions is classical input.
-/


section Induction

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The trace-dual definition of the different exponent works for
non-Galois as well as Galois extensions. -/
def Different (D : ℤ) : Prop :=
  ∀ j : ℤ, (∀ x ∈ lattice E j, Algebra.trace F E x ∈ lattice F 0) ↔ -D ≤ j

/-- Compute the different exponent by testing the trace pairing with
a single nontrivial character and its integral multiples. -/
theorem trace_different (ψ : LocalAddCharData F) :
    Different F E ((traceAddCharData F E ψ).conductor -
      (ramificationIndex F E : ℤ) * ψ.conductor) := by
  let c := -ψ.conductor
  let b := (ramificationIndex F E : ℤ) * c
  obtain ⟨y,hy⟩ := exists_ord_eq F c
  have hy' : ord E (algebraMap F E y) = (b : WithTop ℤ) := by
    rw [ord_algebraMap, hy, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hy₀ := (ord_ne_top_iff E).mp (hy' ▸ WithTop.coe_ne_top :
    ord E (algebraMap F E y) ≠ ⊤)
  intro j
  rw [show (-((traceAddCharData F E ψ).conductor -
      (ramificationIndex F E : ℤ)*ψ.conductor) ≤ j) ↔
      -(traceAddCharData F E ψ).conductor ≤ b + j by
        dsimp [b,c]; rw [mul_neg]; omega,
    ← (traceAddCharData F E ψ).trivialOnLattice_iff]
  constructor
  · intro h x hx
    let u := x / algebraMap F E y
    have hu : u ∈ lattice E j := (div_mem_lattice_iff E _ _ _ _ hy').mpr hx
    have he : x = algebraMap F E y * u := (mul_div_cancel₀ _ hy₀).symm
    rw [traceAddCharData_apply, he, ← Algebra.smul_def, map_smul, smul_eq_mul]
    apply (ψ.trivialOnLattice_iff c).mpr le_rfl
    simpa using mul_mem_lattice F ((mem_lattice F).mpr hy.ge) (h u hu)
  intro h x hx
  by_cases hz : Algebra.trace F E x = 0
  · rw [hz]; exact (lattice F 0).zero_mem
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hz)
  have htr : -ψ.conductor ≤ c + r := by
    apply (ψ.trivialOnLattice_iff _).mp
    intro z hz'
    let t := z / Algebra.trace F E x
    have ht : t ∈ lattice F c := by
      rw [show t = z / Algebra.trace F E x from rfl, div_mem_lattice_iff F _ _ r c hr.symm, add_comm]
      exact hz'
    have ht' : algebraMap F E t ∈ lattice E b := by
      rw [mem_lattice, ord_algebraMap]
      have hle := nsmul_le_nsmul_right ((mem_lattice F).mp ht) (ramificationIndex F E)
      rwa [← WithTop.coe_nsmul, nsmul_eq_mul] at hle
    have he := h _ (mul_mem_lattice E ht' hx)
    rw [traceAddCharData_apply, ← Algebra.smul_def, map_smul, smul_eq_mul,
      show t * Algebra.trace F E x = z from div_mul_cancel₀ _ hz] at he
    exact he
  rw [mem_lattice, ← hr]
  exact WithTop.coe_le_coe.mpr (by dsimp [c] at htr; omega)

/-- Induction of an arbitrary smooth Weil representation with the
different characterized by the trace-dual ideal above. -/
theorem artin_vector_induced (D : ℤ) (hD : Different F E D)
    (U : FDRep ℂ (W E)) (hU : smooth E U) :
    (artinConductor F (vectorInduced F E U) : ℤ) =
      (residueDegree F E : ℤ) * ((artinConductor E U : ℤ) + (Module.finrank ℂ U : ℤ)*D) := by
  obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
  let φ := traceAddCharData F E ψ
  have ht := trace_different F E ψ
  have hφ : φ.conductor = (ramificationIndex F E : ℤ)*ψ.conductor + D := by
    have ha := (ht _).mp ((hD (-D)).mpr le_rfl)
    have hb := (hD _).mp ((ht _).mpr le_rfl)
    dsimp [φ]
    omega
  have he : (artinConductor F (vectorInduced F E U) : ℤ) +
      (Module.finrank ℂ (vectorInduced F E U) : ℤ) * ψ.conductor =
      (residueDegree F E : ℤ) * ((artinConductor E U : ℤ) +
        (Module.finrank ℂ U : ℤ) * φ.conductor) := by
    refine exponent_recovery F (b := (langlandsConstant F E ψ : ℂ)^Module.finrank ℂ U *
      (central E U φ : ℂ)) (central F (vectorInduced F E U) ψ).ne_zero ?_
    intro s
    have h := epsilon_vector_induced F E ψ U hU s
    rw [epsilon, epsilon, power_residueDegree F E, ← mul_assoc] at h
    exact h
  rw [finrank_vectorInduced, finrank_eq_ramificationIndex_mul_residueDegree, hφ] at he
  push_cast at he
  linear_combination he

open CategoryTheory ClassicalArtinLocalConstants CubicEmbeddingRepresentation CubicNormalOverfield
open scoped Classical CubicNormalOverfield

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E] [Algebra.IsSeparable F E] in
private theorem permutation_self_dual (L : Type) [Field L] [Algebra F L] :
    let V := embeddingRepresentation F E L
    Nonempty (V ≅ FDRep.of (Representation.dual V.ρ)) := by
  let V := embeddingRepresentation F E L
  let b : Module.Basis (E →ₐ[F] L) ℂ V := MonoidAlgebra.basis _ _
  let e := b.toDualEquiv
  refine ⟨Action.mkIso e.toFGModuleCatIso fun g => ?_⟩
  ext : 1
  change e.toLinearMap.comp (V.ρ g) = (Representation.dual V.ρ g).comp e.toLinearMap
  have hb (s : L ≃ₐ[F] L) (x : E →ₐ[F] L) : V.ρ s (b x) = b (s.toAlgHom.comp x) := by
    change (embeddingRepresentation F E L).ρ s (MonoidAlgebra.basis (E →ₐ[F] L) ℂ x) =
      MonoidAlgebra.basis (E →ₐ[F] L) ℂ _
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, embeddingRepresentation_single]
  apply b.ext
  intro x
  apply b.ext
  intro y
  change b.toDual (V.ρ g (b x)) (b y) = b.toDual (b x) (V.ρ g⁻¹ (b y))
  rw [hb,hb,b.toDual_apply,b.toDual_apply]
  congr 1
  apply propext
  constructor
  · rintro rfl
    ext z
    exact (g.symm_apply_apply (x z)).symm
  · rintro rfl
    ext z
    exact g.apply_symm_apply (y z)

/-- Fourth-power part of Lemma 2.11, even without tameness. -/
theorem lambda_fourth (ψ : LocalAddCharData F) :
    (langlandsConstant F E ψ : ℂ)^4 = 1 := by
  let L := overfield F E
  obtain ⟨i⟩ := permutation_self_dual F E L
  rw [← Units.val_pow_eq_pow_val,langlandsConstant,lambdaOver_eq_embeddings,
    show 4 = 2*2 by rfl,pow_mul,pow_two (rootNumber _ _ _ _)]
  have h := rootNumber_dual F L ψ (embeddingRepresentation F E L)
  rw [← rootNumber_iso F L ψ _ _ i] at h
  rw [h, ← map_pow, neg_sq, one_pow, map_one, Units.val_one]

end Induction


/-- In a separable totally ramified cubic, the derivative convention
for d used by the explicit calculations equals the trace-dual one. -/
theorem cubic_different (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (hd : Module.finrank F E = 3) (hr : residueDegree F E = 1)
    (π : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))
    (D : ℤ) :
    Different F E D ↔ ord E (Polynomial.aeval (π:E)
      (Polynomial.derivative (minpoly F (π:E)))) = (D : WithTop ℤ) := by
  obtain ⟨d,ho⟩ := WithTop.ne_top_iff_exists.mp
    ((ord_ne_top_iff E).mpr (CubicDifferent.field_minpoly_derivative_ne_zero F E (π:E)))
  have hd' : Different F E d := by
    intro j
    have h := CubicTraceImage.trace_lattice_eq F E hd hr π hπ d ho.symm j
    constructor
    · intro ht
      obtain ⟨x,hx⟩ := exists_ord_eq F ((j+d)/3)
      have hx' : x ∈ Algebra.trace F E '' (lattice E j : Set E) := by
        rw [h,SetLike.mem_coe,mem_lattice,hx]
      obtain ⟨y,hy,rfl⟩ := hx'
      specialize ht y hy
      rw [mem_lattice,hx,WithTop.coe_le_coe] at ht
      omega
    · intro hj x hx
      have ht : Algebra.trace F E x ∈ Algebra.trace F E '' (lattice E j : Set E) :=
        ⟨x,hx,rfl⟩
      rw [h,SetLike.mem_coe] at ht
      exact lattice_antitone F (by omega) ht
  rw [← ho,WithTop.coe_eq_coe]
  constructor
  · intro hD
    have h₁ := (hd' (-D)).mp ((hD (-D)).mpr le_rfl)
    have h₂ := (hD (-d)).mp ((hd' (-d)).mpr le_rfl)
    omega
  · rintro rfl
    exact hd'


/-- The order of an inverse refined Swan representative, before imposing
any conductor normalization. Tate's unramified formula uses arithmetic
Frobenius, the inverse of the uniformizer class. -/
theorem inverse_order (V : FDRep ℂ (W F)) (hs : smooth F V) (ψ : LocalAddCharData F)
    (a : Fˣ) (ha : InverseClass F V ψ a) :
    ord F (a:F) =
      ((-((artinConductor F V : ℤ) + (Module.finrank ℂ V : ℤ) * ψ.conductor) : ℤ) : WithTop ℤ) := by
  let z := Units.mk0 ((2 : ℝ) : ℂ) (by norm_num)
  obtain ⟨y,hy⟩ := exists_ord_eq F 1
  let π := Units.mk0 y ((ord_ne_top_iff F).mp (by simp [hy]))
  have hπ : ord F (π:F) = 1 := hy
  obtain ⟨ν,hu,hz⟩ := exists_unramified_value F π hπ z
  have hν : unramified F (lift F ν) :=
    fun g hg => hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg)
  let n := unitOrder F a
  have hua : a / π^n ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      ord_div, ord_uniformizer_zpow F ((ord_eq_one_iff_isUniformizer F _).mp hπ),
      ord_coe_eq_unitOrder]
    norm_cast
    exact sub_self _
  have hc := hu _ hua
  rw [map_div, map_zpow, hz, div_eq_one] at hc
  obtain ⟨t,ht⟩ := (frobenius_degree F).1
  obtain ⟨g,hg⟩ := (reciprocity F).1 π
  have hf := Fourier.unramified_frobenius F _ hν g (hg.symm ▸ hπ) t ht
  rw [lift_apply F ν g, hg, hz] at hf
  have hr := ha ν (fun u h => hu _ (unitFiltration_le_unitGroup F _ h)) (1/2)
  rw [epsilon_half, epsilon_half, central_unramified F _ hs ψ _ hν t ht,
    hf, inv_zpow, hc, Units.val_mul, Units.val_inv_eq_inv_val, mul_comm] at hr
  have hpow := inv_injective (mul_right_cancel₀ (central F V ψ).ne_zero hr)
  rw [ord_coe_eq_unitOrder]
  norm_cast
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow, Complex.ofReal_zpow]
  simpa only [Units.val_zpow_eq_zpow_val, z, Units.val_mk0] using hpow.symm

/-- An existing representative still represents the class after any tame twist. -/
theorem inverse_tame (V : FDRep ℂ (W F)) (ψ : LocalAddCharData F)
    (a : Fˣ) (ha : InverseClass F V ψ a)
    (η : ContinuousQuasiChar F) (hη : ∀ u ∈ unitFiltration F 1, η u = 1) :
    InverseClass F (twist V (lift F η)) ψ a := by
  intro θ hθ s
  have ht (u : Fˣ) (hu : u ∈ unitFiltration F 1) : (η*θ) u = 1 := by
    rw [ContinuousQuasiChar.mul_apply, hη u hu, hθ u hu, one_mul]
  rw [twist_twist, ← lift_mul, ha _ ht, ha _ hη, ContinuousQuasiChar.mul_apply,
    Units.val_mul, mul_inv_rev, mul_assoc]


section Tame

open CategoryTheory CubicNormalOverfield CubicEmbeddingRepresentation FiniteGaloisRepresentations
open scoped Classical CubicNormalOverfield

/-- A tame quasi-character is trivial on wild inertia. The two tests are
a p-power from smoothness and the order of the multiplicative residue group. -/
theorem tame_lift (χ : ContinuousQuasiChar F) (ht : ∀ x ∈ unitFiltration F 1, χ x = 1)
    (g : W F) (hg : g ∈ (wildMap F).range) : lift F χ g = 1 := by
  obtain ⟨v,rfl⟩ := hg
  let x := recMap F (wildMap F v)
  letI := residueFieldFintype F
  have hx : x ∈ unitGroup F := recMap_mem_unitGroup_of_mem_inertia F _ v.val.property
  have hq : χ x ^ (residueCard F - 1) = 1 := by
    rw [← map_pow]
    apply ht
    let u : ringOfIntegers F := ⟨(x:F),(ord_nonneg_iff_mem_integer F _).mp
      ((mem_unitGroup_iff_ord_eq_zero F _).mp hx).ge⟩
    have hu : residueMap F u ≠ 0 := by
      rw [Ne, residueMap_eq_zero_iff, mem_lattice]
      change ¬ ((1:ℤ):WithTop ℤ) ≤ ord F (x:F)
      rw [(mem_unitGroup_iff_ord_eq_zero F _).mp hx]; norm_num
    have hu' : residueMap F (u^(residueCard F-1)) = residueMap F 1 := by
      rw [map_one,map_pow]
      exact FiniteField.pow_card_sub_one_eq_one _ hu
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice, Units.val_pow_eq_pow_val]
    exact (residueMap_eq_residueMap_iff F _ _).mp hu'
  obtain ⟨S,hS⟩ := ((reciprocity F).2 (lift F χ)).mpr ⟨χ,rfl⟩
  obtain ⟨k,hk⟩ := wild_power_small F v S
  have hv := hS _ hk
  rw [map_pow] at hv
  have hp : residueCharacteristic F ∣ residueCard F := by
    letI : Fact (Nat.Prime (ringChar (ResidueField F))) :=
      ⟨CharP.prime_ringChar (ResidueField F)⟩
    exact (prime_dvd_char_iff_dvd_card (R := ResidueField F)
      (ringChar (ResidueField F))).mp (dvd_refl _)
  have hc : Nat.Coprime (residueCard F-1) (residueCharacteristic F) :=
    Nat.Coprime.of_dvd_right hp
      ((Nat.coprime_self_sub_left (one_lt_residueCard F).le).mpr (Nat.coprime_one_left _))
  exact (pow_eq_one_iff_of_coprime (hc.pow_right k)).mp ⟨hq,hv⟩

/-- Tame characters separate classes of units modulo the principal units. -/
private theorem separate_unit (u : Fˣ) (hu : u ∈ unitGroup F)
    (h : ∀ χ : ContinuousQuasiChar F, (∀ t ∈ unitFiltration F 1, χ t = 1) → χ u = 1) :
    u ∈ unitFiltration F 1 := by
  let v : unitGroup F := ⟨u,hu⟩
  let H := unitFiltrationInside F (Nat.zero_le 1)
  let Q := UnitFiltrationQuotient F 0 1 (Nat.zero_le _)
  let a : Q := QuotientGroup.mk' H v
  suffices ha : a = 1 from (mem_unitFiltrationInside F (Nat.zero_le 1) v).mp
    ((QuotientGroup.eq_one_iff (N:=H) v).mp ha)
  by_contra hn
  have sep (G : Type) [CommGroup G] [Finite G] {x : G} (hx : x ≠ 1) :
      ∃ φ : G →* ℂˣ, φ x ≠ 1 :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  obtain ⟨φ,hφ⟩ := sep Q hn
  let η := (BoundedUnitCharacters.dualEquiv F 0).symm φ
  obtain ⟨y,hy⟩ := exists_ord_eq F 1
  let π := Units.mk0 y ((ord_ne_top_iff F).mp (by simp [hy]))
  obtain ⟨χ,⟨hχ,_⟩,_⟩ := BoundedUnitCharacters.extend F 0 π hy 1 η
  have ht (t : Fˣ) (ht : t ∈ unitFiltration F 1) : χ t = 1 := by
    let w : unitGroup F := ⟨t,unitFiltration_le_unitGroup F _ ht⟩
    exact (hχ w).trans (η.property w ht)
  exact hφ ((hχ v).symm.trans (h χ ht))

/-- Uniqueness of the class, at every rank and for every additive conductor. -/
theorem inverse_unique (V : FDRep ℂ (W F)) (hs : smooth F V) (ψ : LocalAddCharData F)
    (a b : Fˣ) (ha : InverseClass F V ψ a) (hb : InverseClass F V ψ b) :
    a / b ∈ unitFiltration F 1 := by
  apply separate_unit F
  · rw [mem_unitGroup_iff_ord_eq_zero,Units.val_div_eq_div_val,ord_div,
      inverse_order F V hs ψ _ ha,inverse_order F V hs ψ _ hb]
    norm_cast
    exact sub_self _
  intro χ hχ
  have he := (ha χ hχ (1/2)).symm.trans (hb χ hχ (1/2))
  rw [epsilon_half] at he
  rw [map_div,div_eq_one]
  exact Units.ext (inv_injective (mul_right_cancel₀ (central F V ψ).ne_zero he))

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- A fiber of the degree modulo the residue degree has e elements.
Wild inertia preserves this fiber even when p divides the residue degree. -/
theorem wild_fixes (ht : ¬ residueCharacteristic F ∣ ramificationIndex F T)
    (v : W F) (hv : v ∈ (wildMap F).range) (x : Points F T) : v • x = x := by
  letI : Fact (Nat.Prime (residueCharacteristic F)) := ⟨residueCharacteristic_prime F⟩
  let D := frame F T
  let f := residueDegree F T
  letI : NeZero f := ⟨(residueDegree_pos F T).ne'⟩
  let r (g : W F) : ZMod f := Full.degree F g
  have rm (g h : W F) : r (g*h) = r g + r h := by
    simp only [r, Full.degree_mul, Int.cast_add]
  have ri (h : W T) : r (D.i h) = 0 := by
    have he : Full.degree F (inclusion F T h) = (f:ℤ)*Full.degree T h := by
      apply WithTop.coe_injective
      rw [Full.degree,Full.degree, ← ord_coe_eq_unitOrder,recMap_inclusion,coe_normUnits,
        ord_norm,ord_coe_eq_unitOrder,← WithTop.coe_nsmul,nsmul_eq_mul]
    change (Full.degree F (inclusion F T h) : ZMod f) = 0
    rw [he, Int.cast_mul,Int.cast_natCast, ZMod.natCast_self, zero_mul]
  let j (y : Points F T) := r (D.s y)
  have shift (g : W F) (y : Points F T) : j (g • y) = r g + j y := by
    have h := congrArg r (D.s_mul_i_cocycle g y)
    rw [rm,rm,ri,add_zero] at h
    exact h
  let B := {y : Points F T // j y = 0}
  have hb : Nat.card B = ramificationIndex F T := by
    obtain ⟨φ,hφ⟩ := Full.geometric_exists F
    let s (i : ZMod f) := φ^i.val
    have rs (i : ZMod f) : r (s i) = i := by
      have he (n : ℕ) : r (φ^n) = n := by
        induction n with
        | zero => simp [r]
        | succ n ih => rw [pow_succ, rm, ih, show r φ = 1 by simp [r,hφ],Nat.cast_succ]
      exact (he i.val).trans (ZMod.natCast_zmod_val i)
    have rinv (g : W F) : r g⁻¹ = -r g := by
      have h := rm g⁻¹ g
      rw [inv_mul_cancel,show r 1 = 0 by simp [r]] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    let e : Points F T ≃ ZMod f × B :=
      { toFun := fun y => (j y,⟨(s (j y))⁻¹ • y,by rw [shift,rinv,rs,neg_add_cancel]⟩)
        invFun := fun z => s z.1 • z.2.val
        left_inv := fun y => smul_inv_smul _ _
        right_inv := by
          rintro ⟨i,y⟩
          have hy : j (s i • y.val) = i := by rw [shift,rs,y.property,add_zero]
          apply Prod.ext
          · exact hy
          apply Subtype.ext
          change (s (j (s i • y.val)))⁻¹ • s i • y.val = y.val
          rw [hy,inv_smul_smul] }
    have hc := Nat.card_congr e
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Points F T),
      card_embeddings_eq_finrank, finrank_eq_ramificationIndex_mul_residueDegree,
      Nat.card_eq_fintype_card (α := ZMod f), ZMod.card] at hc
    apply Nat.eq_of_mul_eq_mul_left (residueDegree_pos F T)
    exact hc.symm.trans (mul_comm _ _)
  let H := (wildInertia F).map ((toClosureGroup F T).comp (inertia F).subtype)
  have hi : H.Normal ∧ IsPGroup (residueCharacteristic F) H :=
    wild_projection F (overfield F T) (closureMap F T)
  have hstable (g : H) (y : B) : j (g.val • y.val) = 0 := by
    obtain ⟨h,_,he⟩ := g.property
    change toClosureGroup F T h.val = g.val at he
    rw [← he]
    change j (h.val • y.val) = 0
    rw [shift, y.property,add_zero]
    simp [r,(Full.degree_zero_iff F _).mpr h.property]
  letI : MulAction H B :=
    { smul := fun g y => ⟨g.val • y.val,hstable g y⟩
      one_smul := fun y => Subtype.ext (one_smul (overfield F T ≃ₐ[F] overfield F T) y.val)
      mul_smul := fun g h y => Subtype.ext (mul_smul g.val h.val y.val) }
  obtain ⟨y,hy⟩ := hi.2.nonempty_fixed_point_of_prime_not_dvd_card B (by rwa [hb])
  obtain ⟨g,rfl⟩ := hv
  let u := D.s x * (D.s y.val)⁻¹
  have hu : u • y.val = x := by unfold u; rw [mul_smul,inv_smul_eq_iff.mpr
    (D.hs y.val).symm,D.hs]
  have hmem : toClosureGroup F T (wildMap F g) ∈ H := ⟨g.val,g.property,rfl⟩
  have hm := hi.1.conj_mem' _ hmem (toClosureGroup F T u)
  have he : (u⁻¹ * wildMap F g * u) • y.val = y.val := by
    change toClosureGroup F T (u⁻¹ * wildMap F g * u) • y.val = _
    rw [map_mul,map_mul,map_inv]
    exact congrArg Subtype.val (hy ⟨_,hm⟩)
  rwa [mul_smul,mul_smul,hu,inv_smul_eq_iff,hu] at he

end Tame


section Variation

open CategoryTheory CubicNormalOverfield CubicEmbeddingRepresentation FiniteGaloisRepresentations
open scoped Classical CubicNormalOverfield

/-- Tensor product in arbitrary matrix coordinates on the first factor.
This allows the induced restriction and line twist to be used literally. -/
def Tensor (A V U : FDRep ℂ (W F)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ A) (L : U ≃ₗ[ℂ] (ι → V)),
    ∀ (g : W F) (v : U) (i : ι),
      L (U.ρ g v) i = ∑ j, b.repr (A.ρ g (b j)) i • V.ρ g (L v j)

/-- No trivial wild constituent, allowing the zero representation. -/
def Wild (V : FDRep ℂ (W F)) : Prop :=
  ∀ v : V, (∀ g ∈ wildInertia F, V.ρ g.val v = v) → v = 0

/-- A is tame or its last break is strictly below half the first break of V.
By DH81 §0.6, the two tests at r and 2r suffice. -/
def Smaller (A V : FDRep ℂ (W F)) : Prop :=
  (∀ g ∈ (wildMap F).range, A.ρ g = 1) ∨
    ∃ r : ℝ, 0 < r ∧ upperFixed F A r = ⊤ ∧ upperFixed F V (2*r) = ⊥

namespace DH81

/-- Deligne–Henniart, Invent. Math. 64 (1981), §0.5, p.92.
The Artin conductor is the codimension of inertia invariants plus the
nonnegative Swan conductor. This inequality avoids truncated subtraction. -/
axiom artin_lower (V : FDRep ℂ (W F)) (hs : smooth F V) :
    Module.finrank ℂ V - Module.finrank ℂ (inertiaFixed F V) ≤ artinConductor F V

/-- Deligne–Henniart, §§0.4–0.7 pp.91–93, Thm 4.6 and §§4.7–8 pp.110–111,
https://publications.ias.edu/sites/default/files/Number43.pdf.
The specialization to A − dim(A) trivial lines, in arbitrary tensor
coordinates. t lifts the inverse of their γ. In §4.8 the coefficients
defining γ are determined on positive units, unchanged by the unramified
shift |·|^(s−1/2). For V = 0 both sides are the constant 1. -/
axiom variation (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : Wild F V)
    (ψ : LocalAddCharData F) :
    ∃ t : W F, ∀ (A U : FDRep ℂ (W F)), smooth F A → smooth F U →
      Smaller F A V → Tensor F A V U → ∀ s : ℂ, epsilon F U ψ s =
        (determinantCharacter A t : ℂ)⁻¹ * epsilon F V ψ s ^ Module.finrank ℂ A

end DH81

/-- For the virtual representation A−B, dimension zero and determinant
one give exact cancellation at all s. A,B may include repeated terms. -/
theorem determinant_one (V A B U U' : FDRep ℂ (W F))
    (hs : smooth F V) (hw : Wild F V) (hA : smooth F A) (hB : smooth F B)
    (hU : smooth F U) (hU' : smooth F U')
    (h₁ : Smaller F A V) (h₂ : Smaller F B V)
    (h₃ : Tensor F A V U) (h₄ : Tensor F B V U')
    (hd : Module.finrank ℂ A = Module.finrank ℂ B)
    (hdet : determinantCharacter A = determinantCharacter B)
    (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F U ψ s / epsilon F U' ψ s = 1 := by
  have hne : epsilon F U' ψ s ≠ 0 :=
    mul_ne_zero (central F U' ψ).ne_zero (power_ne_zero F _ _)
  apply (div_eq_one_iff_eq hne).mpr
  obtain ⟨t,ht⟩ := DH81.variation F V hs hw ψ
  rw [ht A _ hA hU h₁ h₃, ht B _ hB hU' h₂ h₄,hd,hdet]

private theorem line_tensor (V : FDRep ℂ (W F)) (η : W F →* ℂˣ) :
    Tensor F (lineRep η) V (twist V η) := by
  refine ⟨Unit,inferInstance,Module.Basis.singleton Unit ℂ,(LinearEquiv.funUnique Unit ℂ V).symm,
    fun g v i => ?_⟩
  rw [Fintype.sum_unique]
  change (η g : ℂ) • V.ρ g v = (Module.Basis.singleton Unit ℂ).repr
    ((η g : ℂ) • (Module.Basis.singleton Unit ℂ default)) i • V.ρ g v
  rw [Module.Basis.singleton_repr,Module.Basis.singleton_apply,smul_eq_mul,mul_one]

private theorem variation_inverse (V : FDRep ℂ (W F)) (hs : smooth F V)
    (ψ : LocalAddCharData F) (t : W F)
    (ht : ∀ (A U : FDRep ℂ (W F)), smooth F A → smooth F U →
      Smaller F A V → Tensor F A V U → ∀ s : ℂ, epsilon F U ψ s =
        (determinantCharacter A t : ℂ)⁻¹ * epsilon F V ψ s ^ Module.finrank ℂ A) :
    InverseClass F V ψ (recMap F t) := by
  intro η hη s
  have hsmall : Smaller F (lineRep (lift F η)) V := by
    left
    intro g hg
    change (lift F η g : ℂ) • (LinearMap.id : Module.End ℂ ℂ) = 1
    rw [tame_lift F η hη _ hg,Units.val_one,one_smul]
    rfl
  have hdet : (determinantCharacter (lineRep (lift F η)) t : ℂ) = (η (recMap F t) : ℂ) := by
    change LinearMap.det ((lift F η t : ℂ) • (LinearMap.id : Module.End ℂ ℂ)) = _
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one, lift_apply]
  have hsη : smooth F (lineRep (lift F η)) := Fourier.smooth_line F (canonicalLocalQuasiCharData F η)
  rw [ht _ _ hsη
    (smooth_twist F V _ hs) hsmall (line_tensor F V _), lineRep_finrank, pow_one,hdet]

/-- A unique inverse refined Swan class for any smooth representation
with no wild fixed vectors, including V = 0. -/
theorem refined_swan (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : Wild F V)
    (ψ : LocalAddCharData F) :
    ∃ a : Fˣ, InverseClass F V ψ a ∧
      (∀ b : Fˣ, InverseClass F V ψ b → b / a ∈ unitFiltration F 1) ∧
      (ψ.conductor = -1 → ord F (a:F) = ((-(swan F V : ℤ) : ℤ) : WithTop ℤ)) := by
  obtain ⟨t,ht⟩ := DH81.variation F V hs hw ψ
  have ha := variation_inverse F V hs ψ t ht
  refine ⟨_,ha,fun b hb => inverse_unique F V hs ψ _ _ hb ha,fun hψ => ?_⟩
  have hfix : inertiaFixed F V = ⊥ :=
    bot_unique fun v hv => (Submodule.mem_bot ℂ).mpr (hw v fun g _ => hv g.val g.property)
  have hle := DH81.artin_lower F V hs
  rw [inverse_order F V hs ψ _ ha,hψ,swan]
  rw [hfix, finrank_bot,Nat.sub_zero] at hle ⊢
  congr 2
  omega

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- The tensor of an induced line with V, in the coset basis. -/
private theorem induced_tensor (V : FDRep ℂ (W F)) (η : ContinuousQuasiChar T) :
    Tensor F (induced F T η) V
      (vectorInduced F T (twist (restrict F T V) (lift T η))) := by
  let D := frame F T
  let L : (Points F T → V) ≃ₗ[ℂ] (Points F T → V) :=
    { toFun := fun v x => V.ρ (D.s x) (v x)
      invFun := fun v x => V.ρ (D.s x)⁻¹ (v x)
      map_add' := by intro v w; funext x; exact map_add _ _ _
      map_smul' := by intro c v; funext x; exact map_smul _ _ _
      left_inv := by
        intro v
        funext x
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := by
        intro v
        funext x
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine ⟨Points F T,inferInstance,D.basis (lift T η),L,?_⟩
  intro g v i
  rw [Finset.sum_eq_single (g⁻¹ • i)]
  · have h := D.s_mul_i_cocycle g (g⁻¹ • i)
    rw [smul_inv_smul] at h
    change V.ρ (D.s i) ((lift T η (D.cocycle g (g⁻¹ • i)) : ℂ) •
      V.ρ (D.i (D.cocycle g (g⁻¹ • i))) (v (g⁻¹ • i))) =
        (D.basis (lift T η)).repr ((D.rep _).ρ g (D.basis _ (g⁻¹ • i))) i •
          V.ρ g (V.ρ (D.s (g⁻¹ • i)) (v (g⁻¹ • i)))
    rw [map_smul,← Module.End.mul_apply,← map_mul,h,map_mul,Module.End.mul_apply,
      D.rep_basis,smul_inv_smul,map_smul,Module.Basis.repr_self,Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hj
    have hn : g • j ≠ i := fun he => hj (eq_inv_smul_iff.mpr he)
    change (D.basis _).repr ((D.rep _).ρ g (D.basis _ j)) i • _ = _
    rw [D.rep_basis,map_smul, Module.Basis.repr_self,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hn.symm,smul_zero,zero_smul]
  · simp

private theorem induced_tame (ht : ¬ residueCharacteristic F ∣ ramificationIndex F T)
    (η : ContinuousQuasiChar T) (hη : ∀ x ∈ unitFiltration T 1, η x = 1) :
    ∀ g ∈ (wildMap F).range, (induced F T η).ρ g = 1 := by
  intro g hg
  let D := frame F T
  apply (D.basis (lift T η)).ext
  intro x
  have hx := wild_fixes F T ht g hg x
  have hc : D.cocycle g x ∈ (wildMap T).range := by
    apply (inclusion_mem_wild_iff F T _).mp
    change D.i (D.cocycle g x) ∈ _
    rw [D.i_cocycle,hx]
    exact (inferInstance : (wildMap F).range.Normal).conj_mem' _ hg _
  change (D.rep _).ρ g (D.basis _ x) = D.basis _ x
  rw [D.rep_basis,hx,tame_lift T η hη _ hc,Units.val_one,one_smul]

end Variation


/-- Česnavičius, Local factors valued in normal domains, Remark 1.4,
§3.4 (3.4.1), Corollary 5.11 (pp.2, 8, 14), https://arxiv.org/pdf/1312.3485.
Use coefficients ℂ, additive character −ψ, self-dual measure and V|·|^(1/2).
Then I′=I. The product of the two correcting Frobenius determinants of
Remark 1.4 is q^(−dim V^I), cancelling that same factor in (3.4.1).
This is the inverse formula before changing the sign of ψ. For the
semisimple case compare BH06, §29.4 Proposition (2)–(3), p.190. -/
axiom inverse_formula (V : FDRep ℂ (W F)) (hs : smooth F V) (ψ : LocalAddCharData F) :
    central F V (scaleAddCharData F ψ (-1)) *
      central F (FDRep.of (Representation.dual V.ρ)) ψ = 1

/-- Duality for arbitrary smooth Weil representations at the central point. -/
theorem duality (V : FDRep ℂ (W F)) (hs : smooth F V) (ψ : LocalAddCharData F)
    (ω : ContinuousQuasiChar F) (hω : determinantCharacter V = lift F ω) :
    central F V ψ * central F (FDRep.of (Representation.dual V.ρ)) ψ = ω (-1) := by
  have he := inverse_formula F V hs ψ
  rw [central_additive_scale V hs ω hω,mul_assoc] at he
  apply mul_left_cancel (a := ω (-1))
  rw [he,← map_mul,neg_mul_neg,one_mul,map_one]

/-- Every virtual representation is a difference of two actual ones.
The rank is signed, including the case of a negative virtual rank. -/
theorem virtual_induction (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (V U : FDRep ℂ (W E)) (hs : smooth E V) (ht : smooth E U)
    (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F (vectorInduced F E V) ψ s / epsilon F (vectorInduced F E U) ψ s =
      (langlandsConstant F E ψ : ℂ)^((Module.finrank ℂ V : ℤ) - Module.finrank ℂ U) *
      (epsilon E V (traceAddCharData F E ψ) s / epsilon E U (traceAddCharData F E ψ) s) := by
  rw [epsilon_vector_induced F E ψ V hs,epsilon_vector_induced F E ψ U ht,
    zpow_sub₀ (langlandsConstant F E ψ).ne_zero,zpow_natCast,zpow_natCast,mul_div_mul_comm]

/-- The exponent in eq:epsilon-exponent for any representation without
inertia invariants. The project uses the opposite sign for c(ψ). -/
theorem epsilon_exponent (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : inertiaFixed F V = ⊥)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (s : ℂ) :
    epsilon F V ψ s = (central F V ψ : ℂ) * power F (swan F V : ℤ) s := by
  have hle := DH81.artin_lower F V hs
  rw [epsilon,swan,hψ]
  rw [hi,finrank_bot,Nat.sub_zero] at hle ⊢
  congr 2
  omega


section TameInduction

private theorem tame_of_lift (χ : ContinuousQuasiChar F)
    (ht : ∀ g ∈ (wildMap F).range, lift F χ g = 1) :
    ∀ u ∈ unitFiltration F 1, χ u = 1 := by
  let N := ((lift F χ).comp (inertia F).subtype).ker
  obtain ⟨S,hS⟩ := ((reciprocity F).2 (lift F χ)).mpr ⟨χ,rfl⟩
  have ho : openInertia F N := ⟨S,fun g hg => hS _ hg⟩
  have hw : wildInertia F ≤ N := fun g hg => ht _ ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨hf,_,hp⟩ := tame_quotient F N ho hw
  intro u hu
  let n := (canonicalLocalQuasiCharData F χ).conductor
  apply (pow_eq_one_iff_of_coprime (hp.pow_right n)).mp
  constructor
  · obtain ⟨g,hg⟩ := (reciprocity F).1 u
    let v : inertia F := ⟨g,(mem_inertia_iff_recMap_mem_unitGroup F g).mpr
      (hg.symm ▸ unitFiltration_le_unitGroup F 1 hu)⟩
    have hv : v ^ Nat.card (inertia F ⧸ N) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_pow]
      exact pow_card_eq_one'
    change lift F χ (g ^ Nat.card (inertia F ⧸ N)) = 1 at hv
    rwa [map_pow,lift_apply,hg] at hv
  · have h (k : ℕ) : u ^ (residueCharacteristic F ^ k : ℕ) ∈ unitFiltration F (k+1) := by
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [pow_succ,pow_mul]
        exact Fourier.principal_layer_pow F (k+1) (Nat.succ_pos _) _ ih
    rw [← map_pow]
    exact (canonicalLocalQuasiCharData F χ).isConductor.trivial _
      (unitFiltration_antitone F (Nat.le_succ n) (h n))

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T]

/-- Apply the virtual variation formula to the actual induced line.
Both s and the tame character of T are arbitrary. -/
theorem tame_induction_formula (ht : ¬ residueCharacteristic F ∣ ramificationIndex F T)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : Wild F V)
    (ψ : LocalAddCharData F) (a : Fˣ) (ha : InverseClass F V ψ a)
    (η : ContinuousQuasiChar T) (hη : ∀ u ∈ unitFiltration T 1, η u = 1) (s : ℂ) :
    (langlandsConstant F T ψ : ℂ)^Module.finrank ℂ V *
      epsilon T (twist (restrict F T V) (lift T η)) (traceAddCharData F T ψ) s =
      (η (Units.map (algebraMap F T).toMonoidHom a) : ℂ)⁻¹ *
        ((discriminantDet F T a : ℂ)⁻¹ * epsilon F V ψ s ^ Module.finrank F T) := by
  obtain ⟨t,ht'⟩ := DH81.variation F V hs hw ψ
  have hb := variation_inverse F V hs ψ t ht'
  have hsm := induced_tame F T ht η hη
  have hi := smooth_induced F T η
  obtain ⟨χ,hχ⟩ := determinant_lift F _ hi
  have htχ : ∀ u ∈ unitFiltration F 1, χ u = 1 := by
    apply tame_of_lift
    intro g hg
    rw [← hχ]
    apply Units.ext
    change LinearMap.det ((induced F T η).ρ g) = 1
    rw [hsm _ hg,map_one]
  have hd : determinantCharacter (induced F T η) t =
      discriminantDet F T a * η (Units.map (algebraMap F T).toMonoidHom a) := by
    obtain ⟨g,hg⟩ := (reciprocity F).1 a
    have e := (hb χ htχ (1/2)).symm.trans (ha χ htχ (1/2))
    rw [epsilon_half] at e
    have he : χ (recMap F t) = χ a :=
      Units.ext (inv_injective (mul_right_cancel₀ (central F V ψ).ne_zero e))
    rw [← hg,← determinant_induced,hχ,lift_apply,lift_apply,hg,he]
  have hu := smooth_twist T _ η (smooth_restrict F T _ hs)
  have he := ht' _ _ hi (smooth_vectorInduced F T _ hu) (Or.inl hsm) (induced_tensor F T V η) s
  rw [epsilon_vector_induced F T ψ _ hu,finrank_twist,finrank_restrict,
    induced_finrank,hd,Units.val_mul,mul_inv_rev,mul_assoc] at he
  exact he


theorem tame_restriction (ht : ¬ residueCharacteristic F ∣ ramificationIndex F T)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : Wild F V)
    (ψ : LocalAddCharData F) (a : Fˣ) (ha : InverseClass F V ψ a) (s : ℂ) :
    epsilon T (restrict F T V) (traceAddCharData F T ψ) s =
      ((langlandsConstant F T ψ : ℂ)^Module.finrank ℂ V)⁻¹ *
        ((discriminantDet F T a : ℂ)⁻¹ * epsilon F V ψ s ^ Module.finrank F T) := by
  have he := tame_induction_formula F T ht V hs hw ψ a ha 1 (fun _ _ => rfl) s
  rw [lift_one,twist_one,show ((1 : ContinuousQuasiChar T) _ : ℂ) = 1 from rfl,
    inv_one,one_mul] at he
  rw [← he,inv_mul_cancel_left₀ (pow_ne_zero _ (langlandsConstant F T ψ).ne_zero)]

theorem inverse_tame_restriction (ht : ¬ residueCharacteristic F ∣ ramificationIndex F T)
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hw : Wild F V)
    (ψ : LocalAddCharData F) (a : Fˣ) (ha : InverseClass F V ψ a) :
    InverseClass T (restrict F T V) (traceAddCharData F T ψ)
      (Units.map (algebraMap F T).toMonoidHom a) := by
  intro η hη s
  apply mul_left_cancel₀ (pow_ne_zero (Module.finrank ℂ V) (langlandsConstant F T ψ).ne_zero)
  rw [tame_induction_formula F T ht V hs hw ψ a ha η hη,
    tame_restriction F T ht V hs hw ψ a ha,mul_left_comm ((langlandsConstant F T ψ : ℂ)^_),
    mul_inv_cancel_left₀ (pow_ne_zero _ (langlandsConstant F T ψ).ne_zero)]

end TameInduction


section RankOne

open FiniteGaloisRepresentations StationaryNormalizedCubicLocalConstant

/-- Terms of degrees 2 through p−1 in the truncated exponential of DH81 §0.2. -/
noncomputable def expTail (x : F) :=
  ∑ j ∈ Finset.range (residueCharacteristic F - 2), x^(j+2) / (Nat.factorial (j+2):F)

namespace DH81

/-- Deligne–Henniart, Invent. Math. 64 (1981), §0.2, p.91 and Theorem 4.6
with Lemma 4.7 p.110. Here the virtual test is V − dim(V) and the factor
with no tame constituents is ν. At positive d/2, having only strictly
smaller breaks is equivalent to the upper group fixing all of V.
The unramified shift of ν leaves the prescribed coefficient unchanged. -/
axiom line (ψ : LocalAddCharData F) (V : FDRep ℂ (W F)) (hs : smooth F V)
    (ν : LocalQuasiCharData F) (d : ℕ) (hd : ν.conductor = d+1) (hpos : 0 < d)
    (hgap : upperFixed F V ((d:ℝ)/2) = ⊤)
    (g : W F) (hE : ∀ u : Fˣ, ∀ x : F, x ∈ lattice F ((d/2+1:ℕ):ℤ) →
      (u:F) = 1 + x + expTail F x → ν.character u = ψ.character ((recMap F g:F) * x))
    (s : ℂ) :
    epsilon F (twist V (lift F ν.character)) ψ s = (determinantCharacter V g : ℂ)⁻¹ *
      epsilon F (lineRep (lift F ν.character)) ψ s ^ Module.finrank ℂ V

end DH81

/-- Remove the higher terms of the truncated exponential at the precision
needed in Lemma 4.7. This also works in residual characteristic two. -/
theorem line_twist (ψ : LocalAddCharData F) (V : FDRep ℂ (W F)) (hs : smooth F V)
    (μ : LocalQuasiCharData F) (d : ℕ) (hd : μ.conductor = d+1) (hpos : 0 < d)
    (hgap : upperFixed F V ((d:ℝ)/2) = ⊤)
    (a : Fˣ) (ha : ∀ u ∈ unitFiltration F (d/2+1),
        μ.character u = ψ.character ((a:F) * ((u:F)-1)))
    (g : W F) (hg : recMap F g = a) (s : ℂ) :
    epsilon F (twist V (lift F μ.character)) ψ s = (determinantCharacter V g : ℂ)⁻¹ *
      epsilon F (lineRep (lift F μ.character)) ψ s ^ Module.finrank ℂ V := by
  apply DH81.line F ψ V hs μ d hd hpos hgap g _ s
  intro u x hx hu
  rw [hg]
  have hfact (j : ℕ) (hj : j < residueCharacteristic F) :
      ord F (Nat.factorial j : F) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,ord_mul,ih (by omega),
        ord_natCast_eq_zero_of_lt_residueCharacteristic F (by omega) hj,zero_add]
  have hy : expTail F x ∈ lattice F (μ.conductor:ℤ) := by
    apply (lattice F (μ.conductor:ℤ)).sum_mem
    intro j hj
    rw [Finset.mem_range] at hj
    rw [div_mem_lattice_iff F _ _ _ _ (hfact _ (by omega)),pow_add,pow_two]
    have h0 : x ^ j ∈ lattice F 0 := by
      rw [mem_lattice_zero_iff]
      exact (ringOfIntegers F).pow_mem
        ((mem_lattice_zero_iff F).mp (lattice_antitone F (by omega) hx)) _
    exact lattice_antitone F (by omega) (mul_mem_lattice F h0 (mul_mem_lattice F hx hx))
  let v := principalUnitOf F (d/2) x hx
  have hv : v ∈ unitFiltration F (d/2+1) := principalUnitOf_mem F _ _ _
  have hv' : (v:F) = 1+x := rfl
  have hu' : u ∈ unitFiltration F (d/2+1) := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice,hu,add_assoc,add_sub_cancel_left]
    exact add_mem_lattice F hx (lattice_antitone F (by omega) hy)
  have hdiv : u / v ∈ unitFiltration F μ.conductor := by
    apply (div_mem_unitFiltration_iff_congruentAtDepth F _ _ _
      (unitFiltration_le_unitGroup F _ hu') (unitFiltration_le_unitGroup F _ hv)).2
    rw [congruentAtDepth_iff_sub_mem_lattice,hu,hv',add_sub_cancel_left]
    exact hy
  have h := μ.isConductor.trivial _ hdiv
  rw [map_div,div_eq_one] at h
  rw [h,ha _ hv,hv',add_sub_cancel_left]


/-- The tame identity in the stationary summation lemma as an assertion
about the Weil line, in all residue characteristics and at all s. -/
theorem inverse_line (ψ : LocalAddCharData F)
    (μ : LocalQuasiCharData F) (d : ℕ) (hd : μ.conductor = d+1) (hpos : 0 < d)
    (a : Fˣ) (ha : ∀ u ∈ unitFiltration F (d/2+1),
        μ.character u = ψ.character ((a:F) * ((u:F)-1))) :
    InverseClass F (lineRep (lift F μ.character)) ψ a := by
  intro η hη s
  let χ := canonicalLocalQuasiCharData F η
  have hs := Fourier.smooth_line F χ
  have hgap : upperFixed F (lineRep (lift F χ.character)) ((d:ℝ)/2) = ⊤ := by
    apply (single_break F _ hs (Fourier.irreducible_line F χ) _ (by positivity)).2.mpr
    rw [Fourier.line_swan,lineRep_finrank,Nat.sub_eq_zero_of_le (χ.isConductor.minimal 1 hη)]
    simp only [Nat.cast_zero, Nat.cast_one,mul_one]
    positivity
  obtain ⟨g,hg⟩ := (reciprocity F).1 a
  have he := line_twist F ψ _ hs μ d hd hpos hgap a ha g hg s
  have heq : twist (lineRep (lift F χ.character)) (lift F μ.character) =
      twist (lineRep (lift F μ.character)) (lift F η) := by
    apply congrArg (FDRep.of (V := ℂ) (R := ℂ) (G := W F))
    apply MonoidHom.ext
    intro t
    apply LinearMap.ext
    intro z
    let v : ℂ := z
    change (lift F μ.character t : ℂ) * ((lift F η t : ℂ) * v) =
      (lift F η t : ℂ) * ((lift F μ.character t : ℂ) * v)
    rw [mul_left_comm]
  have hdet : (determinantCharacter (lineRep (lift F χ.character)) g : ℂ) = (η a : ℂ) := by
    change LinearMap.det ((lift F η g : ℂ) • (LinearMap.id : Module.End ℂ ℂ)) = _
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one,
      lift_apply,hg]
  rwa [heq,lineRep_finrank,pow_one,hdet] at he

end RankOne


/-- The odd case of stationary summation. Representatives may be arbitrary
lifts, so this computes the middle-layer quotient sum independently of
how it is represented. The even case is deltaFinite_eq_linearizer_even. -/
theorem stationary_odd (psi : LocalAddCharData F) (nu : LocalQuasiCharData F)
    (a : ℕ) (hm : nu.conductor = 2*a+1) (hl : 1 < nu.conductor)
    (c : Fˣ) (hc : ord F (c : F) = ((-((nu.conductor:ℤ)+psi.conductor)) : WithTop ℤ))
    (hlin : ∀ u ∈ unitFiltration F (a+1),
      nu.character u = psi.character ((c : F) * ((u:F) - 1)))
    (Gamma : AdmissibleGamma F nu psi)
    (δ : Fˣ) (hδ : ord F (δ : F) = ((a : ℤ) : WithTop ℤ))
    (z : ResidueField F → ringOfIntegers F) (hz : ∀ x, residueMap F (z x) = x)
    (y : ResidueField F → Fˣ) (hy : ∀ x, (y x:F) = 1 + (δ:F) * (z x:F)) :
    letI := residueFieldFintype F
    deltaFinite nu psi Gamma =
      (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ *
        ∑ x : ResidueField F, (nu.character (c*y x):ℂ)⁻¹ *
          (psi.character ((c:F)*(y x:F)):ℂ) := by
  letI := residueFieldFintype F
  let hr := lamprechtFormula_stationaryDepth F nu a 1 (by omega) hm hl
  have hb : ord F (((Gamma : Fˣ) : F) * (c : F)) = 0 := by
    rw [ord_mul, Gamma.property, hc]
    norm_cast
    omega
  let b : lattice F ((nu.conductor : ℤ) - (nu.conductor : ℤ)) :=
    ⟨((Gamma : Fˣ) : F) * (c : F), by rw [mem_lattice, hb, sub_self]; simp⟩
  have hclass : latticeQuotientMk F (sub_le_sub_left hr.int_le_conductor (nu.conductor : ℤ)) b =
      stationaryNumeratorClass F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property := by
    apply (latticeQuotientMk_eq_stationaryNumeratorClass_iff
      F nu psi (nu.conductor : ℤ) hr Gamma Gamma.property b).mpr
    intro x
    have hu := hlin (positiveUnitOfLattice F hr.pos x) (positiveUnitOfLattice F hr.pos x).property
    have harg : (b : F) * (x : F) / ((Gamma : Fˣ) : F) = (c : F) * (x : F) := by
      dsimp [b]
      field_simp [Units.ne_zero (Gamma : Fˣ)]
    rw [harg]
    simpa only [coe_positiveUnitOfLattice, add_sub_cancel_left] using hu
  have hrep : lamprechtStationaryRepresentativeUnit F nu psi hr Gamma b hclass =
      (Gamma : Fˣ) * c := by
    apply Units.ext
    rfl
  have hfactor : (nu.character (Gamma : Fˣ) : ℂ) *
      lamprechtElementaryFactor F nu psi Gamma ((Gamma : Fˣ) * c) =
      (nu.character c : ℂ)⁻¹ * (psi.character (c : F) : ℂ) := by
    rw [lamprechtElementaryFactor]
    have harg : ((((Gamma : Fˣ) * c : Fˣ) : F) / ((Gamma : Fˣ) : F)) = (c : F) := by simp
    rw [harg]
    simp only [map_mul, Units.val_mul]
    field_simp [Units.ne_zero (nu.character (Gamma : Fˣ)), Units.ne_zero (nu.character c)]
  have hnorm := lamprechtOdd_hasseSum_norm F nu psi a hm hl Gamma δ hδ b hclass
  have hne := lamprechtOdd_hasseSum_ne_zero F nu psi a hm hl Gamma δ hδ b hclass
  rw [lamprechtOdd F nu psi a hm hl Gamma δ hδ b hclass, hrep, hfactor,
    HasseFunction.sumPhase, phase_of_ne_zero hne, hnorm, div_eq_mul_inv]
  rw [← mul_assoc, mul_comm _ ((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹)]
  congr 1
  rw [HasseFunction.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hlz := (mem_lattice_zero_iff F).mpr (z x).property
  have he := lamprechtHasseFunction_integral_lift F nu psi a hm hl Gamma δ hδ b hclass _ hlz
  rw [show reduce F _ hlz = x from hz x] at he
  have hu : (lamprechtHasseUnit F nu a hm hl δ hδ _ hlz : Fˣ) = y x := by
    apply Units.ext
    rw [lamprechtHasseUnit_coe,hy]
  have he' : (b:F)*(δ:F)*(z x:F) / ((Gamma:Fˣ):F) = (c:F)*((δ:F)*(z x:F)) := by
    dsimp only [b]
    field_simp [Units.ne_zero (Gamma:Fˣ)]
  rw [he,lamprechtHasseValue,hu,he',map_mul nu.character,Units.val_mul,hy,mul_add,mul_one,ContinuousAddChar.map_add_eq_mul,
    Units.val_mul,mul_inv_rev]
  ring


/-- Transport the normalized local converse statement to every additive
conductor. Both twisted central characters are ω·ν³. -/
theorem local_converse (a b : RankThree.AutoClass F)
    (ω : ContinuousQuasiChar F) (ha : a.Scalar ω) (hb : b.Scalar ω)
    (ψ : LocalAddCharData F)
    (he : ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
      (a.twist ν).standardEpsilon ψ s = (b.twist ν).standardEpsilon ψ s) :
    a = b := by
  obtain ⟨φ,hφ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨c,hc⟩ := AdditiveScale.transitive F ψ φ
  have ht (ν : ContinuousQuasiChar F) (s : ℂ) : (a.twist ν).eps φ s = (b.twist ν).eps φ s := by
    rw [← RankThree.AutoClass.epsilon_normalized _ _ hφ,
      ← RankThree.AutoClass.epsilon_normalized _ _ hφ,hc,
      RankThree.AutoClass.epsilon_scale _ _ (RankThree.AutoClass.scalar_twist ha ν),
      RankThree.AutoClass.epsilon_scale _ _ (RankThree.AutoClass.scalar_twist hb ν),he]
  obtain ⟨A,rfl⟩ := RankThree.Auto.cls_surjective a
  obtain ⟨B,rfl⟩ := RankThree.Auto.cls_surjective b
  apply (A.cls_eq_iff B).mpr
  apply GodementJacquet.local_converse F _ _ A.superc B.superc φ hφ ω.toMonoidHom ha hb
  intro ν s
  have h := ht ν s
  rw [← RankThree.Auto.cls_twist, ← RankThree.Auto.cls_twist, RankThree.Auto.eps_cls _ φ hφ,
    RankThree.Auto.eps_cls _ φ hφ] at h
  exact h


section CubicCongruences

open StationaryGaussianFactor StationaryGaussianNormalization

variable [CharP (ResidueField F) 3] (V : FDRep ℂ (W F)) (hs : smooth F V)
  (hw : irreducibleOnWildInertia F V) (hd : Module.finrank ℂ V = 3)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π:F))

include hs hw hd hψ in
/-- The cyclic presentation forces positive Swan. Thus natural subtraction
in the definition of Swan agrees with the integral epsilon exponent. -/
theorem cubic_inverse_order (a : Fˣ) (ha : InverseClass F V ψ a) :
    ord F (a:F) = ((-(swan F V : ℤ) : ℤ) : WithTop ℤ) := by
  have hi : Irreducible F V := ⟨fun L hL => hw.1 L fun g _ => hL g.val, hw.2⟩
  have hpos : 0 < swan F V := by
    obtain ⟨T,_,_,_,_,_,_,_,_,M,_,_,_,_,_,_,_,_,ξ,_,_,_,_,_,b,hb,_,_,he⟩ :=
      wild_cyclic_conductor F V hs hw hd ψ hψ
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at he
    omega
  rw [inverse_order F V hs ψ a ha,hψ,mul_neg_one]
  rw [swan_of_irreducible F V hi (by omega)] at hpos ⊢
  congr 2
  omega

/-- The manuscript Gaussian with the positive square-root normalization. -/
noncomputable def g (ψ : LocalAddCharData F) (π : ringOfIntegers F) (S : ℕ) (a : Fˣ) : ℂ :=
  letI := residueFieldFintype F
  if Even S then (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ *
      ∑ z : ResidueField F, (ψ.character ((a:F) * (π:F)^S * (teichmuller F z:F)^2 / 2) : ℂ)
  else 1

include hψ hπ in
theorem g_fourth (S : ℕ) (a : Fˣ) (ho : ord F (a:F) = ((-(S : ℤ)) : WithTop ℤ)) :
    g F ψ π S a ^ 4 = 1 := by
  have hp : residueCharacteristic F = 3 := ringChar.eq _ 3
  rw [← CubicScalarTwist.stationaryGaussian_fourth F hp ψ hψ S (a:F) ho π hπ]
  congr 1
  by_cases he : Even S
  · have h₂ : ord F (2:F) = 0 :=
      ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
        (by rw [hp]; norm_num)
    have hg := stationaryGaussian_eq_normalized_even F ψ 0 S (Nat.zero_le _)
      (by simpa only [Nat.sub_zero] using he) (by simpa using hψ)
      (CubicDiscriminantCharacter.residue_char_ne_two F hp) h₂ _ π ho hπ
    rw [g, if_pos he]
    simpa only [Nat.sub_zero] using hg.symm
  · rw [g, if_neg he, stationaryGaussian_of_odd F ψ π (Nat.not_even_iff_odd.mp he)]

include hs hw hd hψ hπ

/-- L363. Cube the fractional-power formula of Bushnell–Henniart
and use g⁹ = g. No finite-order determinant condition is imposed. -/
theorem galois_epsilon_congruence (a : Fˣ) (ha : InverseClass F V ψ a)
    (t : W F) (ht : recMap F t = a) :
    ThreePrimary ((central F V ψ : ℂ)^3 * (determinantCharacter V t : ℂ) /
      g F ψ π (swan F V) a) := by
  have hi : Irreducible F V := ⟨fun L hL => hw.1 L fun g _ => hL g.val, hw.2⟩
  have ho := cubic_inverse_order F V hs hw hd ψ hψ a ha
  have hg := g_fourth F ψ hψ π hπ _ a ho
  obtain ⟨r,hr,k,hk⟩ := ClassicalRefinement.congruence F (ringChar.eq _ 3) V hs hi hw hd
    ψ hψ a ha _ ho π hπ t ht
  let G := g F ψ π (swan F V) a
  change ((central F V ψ : ℂ)/(r * G^3)) ^ (3^k : ℕ) = 1 at hk
  have hg' : (G^3)^3 = G := by
    rw [← pow_mul, show 3*3 = 4*2+1 by rfl, pow_succ, pow_mul, hg, one_pow, one_mul]
  have he := congrArg (fun u : ℂ => u^3) hk
  rw [pow_right_comm, div_pow, mul_pow, hr, hg', ← div_div,
    div_inv_eq_mul, one_pow] at he
  exact ⟨k,he⟩

/-- L390, including inseparable E/F and arbitrary x, ξ and ν. -/
theorem cubic_source_congruence
    (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Module.Finite F E] (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (ξ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F)
    (hdet : ∀ t : W F, determinantCharacter V t =
      ξ (Units.map (algebraMap F E).toMonoidHom (recMap F t)) * ν (recMap F t)^3)
    (x : Eˣ) (ha : InverseClass F V ψ (normUnits F E x)) :
    ThreePrimary ((central F V ψ : ℂ) * (ξ x : ℂ) * (ν (normUnits F E x) : ℂ) *
      g F ψ π (swan F V) (normUnits F E x)) := by
  let a := normUnits F E x
  obtain ⟨t,ht⟩ := (reciprocity F).1 a
  have hg := g_fourth F ψ hψ π hπ _ a (cubic_inverse_order F V hs hw hd ψ hψ _ ha)
  have hc := galois_epsilon_congruence F V hs hw hd ψ hψ π hπ a ha t ht
  have hu : ThreePrimary (↑(ξ (x^3 / Units.map (algebraMap F E).toMonoidHom a)) : ℂ) := by
    obtain ⟨k,hk⟩ := CubicSourceUnits.quasiChar_pow F E hdeg hres (ringChar.eq _ 3) x ξ
    exact ⟨k,by rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hk⟩
  rw [map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at hu
  rw [hdet, ht, Units.val_mul, Units.val_pow_eq_pow_val] at hc
  have hg' : g F ψ π (swan F V) a ≠ 0 := by intro he; simp [he] at hg
  apply ThreePrimary.of_cube
  convert hc.mul hu using 1
  unfold a at *
  field_simp
  ring_nf
  rw [hg]

end CubicCongruences


section CubicInduction

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]
  (hd : Module.finrank F E = 3) (hr : residueDegree F E = 1)
  (hp : residueCharacteristic F = 3)
  (w : ℕ) (π : ringOfIntegers E) (hπ : (ValuativeRel.valuation E).IsUniformizer (π:E))
  (hD : ord E (Polynomial.aeval (π:E) (Polynomial.derivative (minpoly F (π:E)))) =
    (((w:ℤ) + 2) : WithTop ℤ))

include hd hr hp hπ hD

/-- On the layer j > w/2 with j+w = 3d, the norm has leading term the trace.
Between such layers the trace bound alone suffices. -/
private theorem norm_remainder (j d r : ℕ)
    (hd₁ : ((j : ℤ) + (w+2)) / 3 ≥ d)
    (hjr : r ≤ j) (hdr : r ≤ 2*d)
    (hd₂ : ((j : ℤ) + j + (w+2)) / 3 ≥ r)
    (x : E) (hx : x ∈ lattice E (j:ℤ)) :
    Algebra.trace F E x ∈ lattice F (d:ℤ) ∧
      Algebra.norm F (1+x) - (1 + Algebra.trace F E x) ∈ lattice F (r:ℤ) := by
  have htr {k : ℤ} {y : E} (hy : y ∈ lattice E k) :
      Algebra.trace F E y ∈ lattice F ((k + (w + 2)) / 3) := by
    change Algebra.trace F E y ∈ (lattice F _ : Set F)
    rw [← CubicTraceImage.trace_lattice_eq F E hd hr π hπ ((w:ℤ)+2) hD]
    exact ⟨y,hy,rfl⟩
  have hT := lattice_antitone F hd₁ (htr hx)
  refine ⟨hT, ?_⟩
  have h₂ : ord F (2:F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hp]; norm_num)
  have hne : (2:F) ≠ 0 := (ord_ne_top_iff F).mp (by simp [h₂])
  rw [StationaryCubicNormExpansion.norm_one_add_cubic F E hd hne,
    add_assoc (1 + _), add_sub_cancel_left]
  apply add_mem_lattice F
  · rw [div_mem_lattice_iff F 2 _ 0 _ h₂, pow_two, pow_two, zero_add]
    exact sub_mem_lattice F (lattice_antitone F (by omega) (mul_mem_lattice F hT hT))
      (lattice_antitone F hd₂ (htr (mul_mem_lattice E hx hx)))
  · apply lattice_antitone F (Int.ofNat_le.mpr hjr)
    rw [mem_lattice, ord_norm, hr, one_nsmul]
    exact hx

/-- The obstruction is direct and includes non-Galois cubics. If a norm
pullback is nontrivial at m, its downstairs conductor exceeds ⌈(m+w)/3⌉.
Lift the last nontrivial layer back along the trace at depth 3d-w > m. -/
private theorem no_norm_pullback (m : ℕ) (hm : w < 2*m) (hm₃ : ¬ 3 ∣ m+w)
    (ξ : LocalQuasiCharData E) (hξ : ξ.conductor = m+1)
    (ν : LocalQuasiCharData F) :
    (∀ u : Eˣ, ν.character (normUnits F E u) = ξ.character u) → False := by
  intro hN
  have hχ : IsMultiplicativeConductor E ξ.character (m+1) := hξ ▸ ξ.isConductor
  have hb : (m+w+2)/3 < ν.conductor := by
    by_contra! h
    apply hχ.not_trivialOnPredecessor
    intro u hu
    rw [← hN]
    apply ν.isConductor.trivial
    have hx := unit_displacement_mem E (by omega : 0 < m) hu
    obtain ⟨ht,he⟩ := norm_remainder F E hd hr hp w π hπ hD m ((m+w+2)/3)
      ((m+w+2)/3) (by omega) (by omega) (by omega) (by omega) _ hx
    have hh := add_mem_lattice F he ht
    rw [show 1 + ((u:E)-1) = (u:E) by ring, sub_add_eq_sub_sub, sub_add_cancel] at hh
    apply unitFiltration_antitone F h
    generalize hk : (m+w+2)/3 = k at hh ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [mem_unitFiltration_succ_iff_sub_mem_lattice, coe_normUnits, norm_apply]
      exact hh
  let d := ν.conductor - 1
  have he : ν.conductor = d+1 := by unfold d; omega
  let j := 3*d-w
  have hj : m < j := by unfold j; omega
  have hjd : j+w = 3*d := by unfold j; omega
  have hν : IsMultiplicativeConductor F ν.character (d+1) := he ▸ ν.isConductor
  apply hν.not_trivialOnPredecessor
  intro v hv
  have hy := unit_displacement_mem F (by omega : 0 < d) hv
  have htr : (v:F)-1 ∈ Algebra.trace F E '' (lattice E (j:ℤ) : Set E) := by
    rw [CubicTraceImage.trace_lattice_eq F E hd hr π hπ ((w:ℤ)+2) hD,
      show ((j:ℤ) + (w+2))/3 = d by omega]
    exact hy
  obtain ⟨x,hx,hxv⟩ := htr
  have he' := (norm_remainder F E hd hr hp w π hπ hD j d (d+1)
    (by omega) (by omega) (by omega) (by omega) x hx).2
  rw [hxv, show 1 + ((v:F)-1) = (v:F) by ring] at he'
  have hx' := lattice_antitone E (show ((m+1:ℕ) : ℤ) ≤ (j:ℤ) by omega) hx
  let u := principalUnitOf E m x hx'
  have hu : u ∈ unitFiltration E (m+1) := principalUnitOf_mem E _ _ _
  have hu₀ : normUnits F E u ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero, coe_normUnits, norm_apply, ord_norm, hr, one_nsmul]
    exact (mem_unitGroup_iff_ord_eq_zero E u).mp (unitFiltration_le_unitGroup E _ hu)
  have hdiv : normUnits F E u / v ∈ unitFiltration F (d+1) := by
    rw [div_mem_unitFiltration_iff_congruentAtDepth F _ _ _ hu₀
      (unitFiltration_le_unitGroup F _ hv), congruentAtDepth_iff_sub_mem_lattice]
    exact he'
  have hc := hν.trivial _ hdiv
  rw [map_div, div_eq_one, hN, hχ.trivial _ hu] at hc
  exact hc.symm

/-- The totally ramified assertion of L657, without any
Galois assumption or a prescribed family of twist conductors. -/
theorem cubic_induction (ξ : LocalQuasiCharData E)
    (hm : w < 2*(ξ.conductor - 1)) (hm₃ : ¬ 3 ∣ (ξ.conductor - 1) + w) :
    let V := induced F E ξ.character
    Irreducible F V ∧ swan F V = ξ.conductor - 1 + w ∧ irreducibleOnWildInertia F V := by
  have hi : Irreducible F (induced F E ξ.character) := by
    apply CubicWeil.irreducible_induced F E hd
    intro ν he
    apply no_norm_pullback F E hd hr hp w π hπ hD _ hm hm₃ ξ (by omega)
      (canonicalLocalQuasiCharData F ν)
    exact fun u => DFunLike.congr_fun he u
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have ha := artin_induced_of_residueDegree_one F E hr ψ ξ
  rw [CubicTraceImage.traceAddCharData_conductor F E hd hr w π hπ hD ψ hψ, hd, hψ] at ha
  have hdim := (induced_finrank F E ξ.character).trans hd
  have hs : swan F (induced F E ξ.character) = ξ.conductor - 1 + w := by
    rw [swan_of_irreducible F _ hi (by omega), hdim]
    omega
  refine ⟨hi,hs,irreducible_wild F _ ψ (smooth_induced F E ξ.character) hi ?_ 1 ?_⟩
  · rw [hdim, hs]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hm₃
  · rw [hdim, hp, pow_one]

end CubicInduction


/-- L676 assuming only that no cubic extension induces the
given irreducible representation. In fact only the unramified case of
the exclusion is used. -/
theorem primitive_rank_one [CharP (ResidueField F) 3]
    (V : FDRep ℂ (W F)) (hs : smooth F V) (hi : Irreducible F V)
    (hd : Module.finrank ℂ V = 3)
    (hp : ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
      [Module.Finite F L] [IsGalois F L], Module.finrank F L = 3 → residueDegree F L = 3 →
      ∀ ξ : ContinuousQuasiChar L, ¬ Nonempty (V ≅ induced F L ξ)) :
    ∃ (T : Type) (_ : Field T) (_ : ValuativeRel T) (_ : TopologicalSpace T)
      (_ : IsNonarchimedeanLocalField T) (_ : Algebra F T) (_ : ValuativeExtension F T)
      (_ : Module.Finite F T) (_ : IsGalois F T)
      (M : Type) (_ : Field M) (_ : ValuativeRel M) (_ : TopologicalSpace M)
      (_ : IsNonarchimedeanLocalField M) (_ : Algebra T M) (_ : ValuativeExtension T M)
      (_ : Module.Finite T M) (_ : IsGalois T M) (ξ : LocalQuasiCharData M),
      (∃ k : ℕ, Module.finrank F T = 2^k) ∧ Module.finrank T M = 3 ∧ residueDegree T M = 1 ∧
      Nonempty (restrict F T V ≅ induced T M ξ.character) ∧
      ∃ D : ℤ, Different T M D ∧
        (ramificationIndex F T : ℤ) * (swan F V : ℤ) = (ξ.conductor : ℤ) + D - 3 := by
  have h : Nat.card (unramifiedTwists F V) ≠ 3 := by
    intro he
    obtain ⟨L,_,_,_,_,_,_,_,_,hL,hr,χ,i⟩ := unramified_induction F V hs hi hd he
    exact hp L hL hr χ i
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,⟨i⟩,hw',
      b,hb,_,hgt,hrel⟩ :=
    wild_cyclic_conductor F V hs (wild_of_not_three F V hs hi hd h) hd ψ hψ
  obtain ⟨φ,hφ⟩ := CubicResidueData.exists_conductor_neg_one T
  refine ⟨T,f,v,t,l,a,u,d,hgal,M,f',v',t',l',a',u',d',hgal',ξ,hk,hdeg,hres,⟨i⟩,_,
    trace_different T M φ,?_⟩
  have he := artin_induced_of_residueDegree_one T M hres φ ξ
  have hs' := swan_tame_restriction F T (ringChar.eq _ 3) (by
    obtain ⟨k,hk⟩ := hk
    rw [hk]
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) ψ hψ V hs
      (wild_of_not_three F V hs hi hd h) (by omega) _ hw' i
  have hi' : Irreducible T (induced T M ξ.character) :=
    ⟨fun L hL => hw'.1 L fun g _ => hL g.val, hw'.2⟩
  have hdim := (induced_finrank T M ξ.character).trans hdeg
  have he' := finrank_eq_ramificationIndex_mul_residueDegree T M
  rw [hdeg,hres,mul_one] at he'
  rw [swan_of_irreducible T _ hi' (by omega), hdim] at hs'
  rw [hdeg,hφ] at he
  rw [← he', hφ, ← Nat.cast_mul]
  omega


section TypeDimension

open ClassicalIntertwining GodementJacquet Section17Supercuspidal CompactLineCriterion
open AutomorphicCubic

variable {F} {m : ℕ} (A D : CubicParameter F m)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)

private theorem weight_transport {g : Group3 F} (h : A.SameAt D g)
    (v : weightSpace ρ A.H A.θ) : ρ g⁻¹ v.val ∈ weightSpace ρ D.H D.θ := by
  rintro ⟨k,hk⟩
  have hk' := (h.2.1 k).mp hk
  rw [h.2.2 _ hk hk', ← map_smul, ← v.property ⟨_,hk'⟩]
  simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel_left]

/-- The dimension concerns the original character, even if the proof
of the index formula uses an adapted stratum in a different basis. -/
theorem weight_dimension_same (h : A.Same D) :
    Module.finrank ℂ (weightSpace ρ A.H A.θ) =
      Module.finrank ℂ (weightSpace ρ D.H D.θ) := by
  obtain ⟨g,h⟩ := h
  have h' : D.SameAt A g⁻¹ := h.symm
  let L : weightSpace ρ A.H A.θ ≃ₗ[ℂ] weightSpace ρ D.H D.θ :=
    { toFun := fun v => ⟨_,weight_transport A D ρ h v⟩
      invFun := fun v => ⟨_,weight_transport D A ρ h' v⟩
      map_add' := fun v w => Subtype.ext (map_add _ v.val w.val)
      map_smul' := fun z v => Subtype.ext (map_smul (ρ g⁻¹) z v.val)
      left_inv := by
        intro v
        apply Subtype.ext
        change ρ g⁻¹⁻¹ (ρ g⁻¹ v.val) = v.val
        rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
      right_inv := by
        intro v
        apply Subtype.ext
        change ρ g⁻¹ (ρ g⁻¹⁻¹ v.val) = v.val
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] }
  exact L.finrank_eq

private theorem principal_index (hchar : residueCharacteristic F = 3) (hm : 0 < m) :
    Subgroup.relIndex A.H
      (principalProduct F A.E A.degree A.res A.pi A.uniformizer ((m+1)/2) (by omega)) =
        if Even m then residueCard F ^ 2 else 1 := by
  split
  · rename_i he
    obtain ⟨h,he⟩ := he
    simp only [CubicParameter.H,simpleGroup,show m / 2 + 1 = h + 1 by omega,
      show (m+1)/2 = h by omega]
    exact principalProduct_relIndex F A.E A.degree A.res A.pi A.uniformizer h (by omega) hchar
  · rename_i he
    obtain ⟨h,he⟩ := Nat.not_even_iff_odd.mp he
    simp only [CubicParameter.H,simpleGroup,show m / 2 + 1 = (m+1)/2 by omega,
      Subgroup.relIndex_self]

theorem simple_dimension (hchar : residueCharacteristic F = 3) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hs : A.IsSimple ψ)
    (hρ : IsSupercuspidal ρ) (ho : Occurs ρ A.H A.θ) :
    (Module.finrank ℂ (weightSpace ρ A.H A.θ))^2 = Subgroup.relIndex A.H
      (principalProduct F A.E A.degree A.res A.pi A.uniformizer ((m+1)/2) (by omega)) := by
  obtain ⟨D,h,had,hocc,_⟩ := A.adapted_model ψ hψ hchar hp hs ρ hρ ho
  rw [weight_dimension_same A D ρ h, adapted_dimension F D.E D.degree D.res D.pi D.uniformizer
    m hm hp ψ hψ hchar D.β D.order D.θ had ρ hρ hocc,
    principal_index A hchar hm,principal_index D hchar hm]

end TypeDimension

end GL3LLC.ManuscriptLocalAudit
