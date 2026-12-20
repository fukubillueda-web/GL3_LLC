import GL3LLC.IwahoriNormalizer
import GL3LLC.GodementFiniteFormula

/-!
# The Swan exponent of an occurring Iwahori character

For a nonzero eigenvector on a positive unit layer, average a normalized
algebraic functional over that layer. This gives the smooth coefficient
needed by Godement–Jacquet. For a shift by −m, the dual integral is supported
at determinant order −m. Thus the functional equation gives the exponent
even when m is divisible by three.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.IwahoriFixedEquality

open Section17IwahoriPowers IwahoriUnits IwahoriTopology GodementJacquet IwahoriCosetIntegral
open Section17Supercuspidal Section17ClassicalDepth Section17IwahoriFixedVector Section17DeterminantDepth

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)

/-- The algebraic dual suffices to give a locally constant coefficient since every
vector has open stabilizer. -/
theorem continuous_coefficient (hs : IsSmooth ρ) (v : V) (p : Module.Dual ℂ V) :
    Continuous (fun g : Group3 F => p (ρ g v)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  obtain ⟨a, ha, hfix⟩ := hs v
  let n : ℤ := 3 * (a : ℤ)
  have hn : 0 < n := by unfold n; omega
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (U F n hn : Set (Group3 F)),
    (isOpen_U F n hn).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe] using (U F n hn).one_mem
  intro x hx
  have h := (mem_U F n hn _).mp (show g⁻¹ * x ∈ U F n hn from hx)
  have h' : HasEntryDepth F a ((g⁻¹ * x).val - 1) := by
    intro i j
    exact lattice_antitone F (by unfold entryDepth n; omega) (h i j)
  have hf : ρ (g⁻¹ * x) v = v := by
    have he : oneAddGL F ha _ h' = g⁻¹ * x := by
      apply Units.ext
      rw [coe_oneAddGL, add_sub_cancel]
    simpa only [he] using hfix _ h'
  have hfx := congrArg (ρ g) hf
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hfx
  exact congrArg p hfx

/-- Haar averaging extends an eigenline to an eigenfunctional with the same
character in the formula for left translation. -/
theorem eigenfunctional (hs : IsSmooth ρ)
    (K : Subgroup (Group3 F)) (hK : IsCompact (K : Set (Group3 F)))
    (χ : Group3 F → ℂ) (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ K, ρ u v = χ u • v) :
    ∃ l : Module.Dual ℂ V, l v = 1 ∧ ∀ u ∈ K, ∀ w, l (ρ u w) = χ u * l w := by
  have hp : ¬ ∀ p : Module.Dual ℂ V, p v = 0 := mt (Module.forall_dual_apply_eq_zero_iff ℂ v).mp hv
  obtain ⟨p,hp⟩ := not_forall.mp hp
  let t : Module.Dual ℂ V := (p v)⁻¹ • p
  have ht : t v = 1 := by
    unfold t
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace K := borel _
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⊤
  have hμ : μ.real Set.univ = 1 := by
    rw [Measure.real_def, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact (congrArg ENNReal.toReal Measure.haarMeasure_self).trans ENNReal.toReal_one
  let A (w : V) (g : K) := t (ρ g.val v) * t (ρ g.val⁻¹ w)
  have hint (w : V) : Integrable (A w) μ := by
    have hc : Continuous (A w) :=
      ((continuous_coefficient F ρ hs v t).comp continuous_subtype_val).mul
        ((continuous_coefficient F ρ hs w t).comp continuous_subtype_val.inv)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l : Module.Dual ℂ V :=
    { toFun := fun w => ∫ g, A w g ∂μ
      map_add' := by
        intro w z
        have h (g : K) : A (w+z) g = A w g + A z g := by
          simp only [A, map_add, mul_add]
        simp_rw [h]
        exact integral_add (hint w) (hint z)
      map_smul' := by
        intro c w
        have h (g : K) : A (c • w) g = c * A w g := by
          simp only [A, map_smul, smul_eq_mul]
          ring
        simp_rw [h]
        exact integral_const_mul c _ }
  have hχ (g : K) : t (ρ g.val v) = χ g.val := by
    rw [heig _ g.property, map_smul, ht, smul_eq_mul, mul_one]
  refine ⟨l, ?_, ?_⟩
  · have h (g : K) : A v g = 1 := by
      have he : t (ρ g.val⁻¹ (ρ g.val v)) = 1 := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, ht]
      rw [heig g.val g.property, map_smul, map_smul, smul_eq_mul] at he
      unfold A
      rw [hχ, he]
    change (∫ g, A v g ∂μ) = 1
    simp_rw [h]
    rw [integral_const, hμ, one_smul]
  · intro u hu w
    let k : K := ⟨u,hu⟩
    have h (g : K) : A (ρ u w) (k * g) = χ u * A w g := by
      unfold A
      rw [hχ g, Subgroup.coe_mul, mul_inv_rev, ← Module.End.mul_apply, ← map_mul ρ,
        show g.val⁻¹ * k.val⁻¹ * u = g.val⁻¹ from inv_mul_cancel_right _ _, map_mul, Module.End.mul_apply,
        heig g.val g.property, map_smul, map_smul, smul_eq_mul, hχ k, show k.val = u from rfl]
      ring
    change (∫ g, A (ρ u w) g ∂μ) = χ u * ∫ g, A w g ∂μ
    rw [← integral_mul_left_eq_self _ k]
    simp_rw [h]
    exact integral_const_mul _ _

/-- An occurring trace character gives a smooth matrix coefficient with its
left transformation law, normalized to take value one at the identity. -/
theorem exists_coefficient (hs : IsSmooth ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (N : ℤ) (hn : 0 < N) (β : Group3 F) (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F N hn, ρ u v = (ψ.character (β.val * (u.val - 1)).trace : ℂ) • v) :
    ∃ f, LinearPhase F ψ β N hn f ∧ IsCoefficient F ρ f := by
  obtain ⟨l,hl,hleft⟩ := eigenfunctional F ρ hs (U F N hn) (isCompact_U F N hn)
    (fun u => (ψ.character (β.val * (u.val - 1)).trace : ℂ)) v hv heig
  refine ⟨fun g => l (ρ g v), ⟨by simp only [map_one, Module.End.one_apply, hl], ?_⟩,
    v, l, fun _ => rfl, ?_⟩
  · intro u hu g
    simp only [map_mul, Module.End.mul_apply, hleft u hu]
  · obtain ⟨n,hβ⟩ := exists_layer F β.val
    let M := max N ((n : ℤ) + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hm : 0 < M := hn.trans_le hNM
    have hdual : InIwahoriPower F (1 - M) β.val :=
      inIwahoriPower_antitone F (by unfold M; omega) hβ
    refine ⟨U F M hm, isOpen_U F M hm, ?_⟩
    intro u hu w
    have htr := (IwahoriTraceDual.trace_dual F ψ hψ M β.val).mpr hdual _
      ((mem_U F M hm u).mp hu)
    rw [hleft u (U_antitone F hn hm hNM hu), Matrix.trace_mul_comm, htr, Units.val_one, one_mul]

/-- A compact positive layer has only finitely many cosets modulo a
deeper open unit group. -/
private theorem representatives (R N : ℤ) (hr : 0 < R) (hn : 0 < N) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → Group3 F),
      (∀ i, y i ∈ U F R hr) ∧
      (∀ i j, (y i)⁻¹ * y j ∈ U F N hn → i = j) ∧
      ∀ g ∈ U F R hr, ∃ i, (y i)⁻¹ * g ∈ U F N hn := by
  classical
  let H := U F N hn
  let q : Group3 F → Group3 F ⧸ H := QuotientGroup.mk
  let S := q '' (U F R hr : Set (Group3 F))
  letI : DiscreteTopology (Group3 F ⧸ H) :=
    QuotientGroup.discreteTopology (isOpen_U F N hn)
  have hS : S.Finite :=
    ((isCompact_U F R hr).image (show Continuous q from QuotientGroup.continuous_mk)).finite_of_discrete
  have he (i : S) : ∃ g ∈ U F R hr, q g = i.val := i.property
  choose y hy hq using he
  refine ⟨S, hS.fintype, y, hy, ?_, ?_⟩
  · intro i j h
    apply Subtype.ext
    rw [← hq, ← hq]
    exact QuotientGroup.eq.mpr h
  · intro g hg
    let i : S := ⟨q g, g, hg, rfl⟩
    exact ⟨i, QuotientGroup.eq.mp (hq i)⟩

/-- The dual zeta integral has a single determinant order. The two Haar
volumes and the finite sum affect only the constant, so calculating them
is unnecessary for recovering the conductor. -/
theorem swan_of_phase (hρ : IsSupercuspidal ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m : ℕ) (N : ℤ) (hn : 0 < N) (hle : N ≤ (m : ℤ)) (hhalf : (m : ℤ) + 1 ≤ 2*N)
    (β : Group3 F) (hβ : IwahoriNormalizer.HasShift F (-(m : ℤ)) β)
    (f : Group3 F → ℂ) (hf : LinearPhase F ψ β N hn f) (hc : IsCoefficient F ρ f) :
    swanConductor F ρ = m := by
  let R := (m : ℤ) + 1 - N
  have hr : 0 < R := by unfold R; omega
  obtain ⟨ι,hι,y,hy,hsep,hcover⟩ := representatives F R N hr hn
  letI : MeasurableSpace (Mat F) := borel _
  letI : BorelSpace (Mat F) := ⟨rfl⟩
  letI : MeasurableSpace (Group3 F) := borel _
  letI : BorelSpace (Group3 F) := ⟨rfl⟩
  obtain ⟨μ,dg,hμ,hdg,_,hfe⟩ := functional_equation F ρ hρ ψ hψ
  have heq := hfe _ f (test_schwartz F ψ hψ N 1 β.val) hc
  obtain ⟨hs,hint,hz⟩ := primal F ψ dg N hn β f hf
  obtain ⟨hs',hint',hz'⟩ := dual F ψ dg hψ μ (m : ℤ) N R rfl hr hn (by unfold R; omega)
    β hβ.1 (by simpa only [neg_neg] using hβ.2) hβ.det_order f hf y hy hsep
    (fun g hg _ => hcover g hg)
  have hne : (dg.real (U F N hn : Set (Group3 F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measureReal_U_ne_zero F dg N hn)
  have hq : (residueCard F : ℂ) ≠ 0 := by
    letI := residueFieldFintype F
    exact_mod_cast (Fintype.card_pos (α := ResidueField F)).ne'
  let z := ((μ.real (layer F N) : ℂ) * ∑ i, summand F ψ β f (y i)) *
    (residueCard F : ℂ) ^ ((m : ℂ) * (3/2))
  apply swan_of_formula F ρ ψ m z
  intro s
  have h := heq 0 (m : ℤ) hs hs' hint hint' s
  rw [hz, hz', Int.cast_zero, zero_mul, Complex.cpow_zero, mul_one, Int.cast_natCast] at h
  apply mul_right_cancel₀ hne
  rw [← h, EpsilonPower.power, Int.cast_natCast,
    show (m : ℂ) * (2-s) = (m : ℂ) * (3/2) + (m : ℂ) * (1/2-s) by ring,
    Complex.cpow_add _ _ hq]
  unfold z
  ring

/-- Equality in the rank-three character assertion of
`lem:Iwahori-fixed-conductor`, with no coprimality restriction. -/
theorem swan_eq (hρ : IsSupercuspidal ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m N : ℕ) (hN : 0 < N) (hle : N ≤ m) (hhalf : m+1 ≤ 2*N)
    (β : Group3 F) (hβ : IwahoriNormalizer.HasShift F (-(m : ℤ)) β)
    (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F (N : ℤ) (by omega),
      ρ u v = (ψ.character (β.val * (u.val - 1)).trace : ℂ) • v) :
    swanConductor F ρ = m := by
  obtain ⟨f,hf,hc⟩ := exists_coefficient F ρ hρ.smooth ψ hψ (N : ℤ) (by omega) β v hv heig
  exact swan_of_phase F ρ hρ ψ hψ m N (by omega) (by omega) (by omega) β hβ f hf hc

end
end GL3LLC.IwahoriFixedEquality
