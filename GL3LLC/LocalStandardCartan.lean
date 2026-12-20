import GL3LLC.LocalStandardHermite
import GL3LLC.SteinbergSpace

/-!
# Square integrability and the unitary convergence half-plane

Group the Cartan decomposition by total determinant degree. This avoids
a separate sum over the centre. For a fixed degree, projection modulo
the centre identifies a shell with a subset of the quotient modulo the
compact central units. The elementary inequality `ab ≤ a² + b²` gives
the required absolute convergence from the two separate bounds.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.Full.LocalStandard

open GeneralIwahori

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {b : ℕ} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Godement–Jacquet standard factors, using the reciprocal roots in
`Factor`. The second multiset records the dual roots after `X ↦ 1/(qX)`. -/
axiom datum (ρ : Representation ℂ (GroupN F b) V) (ψ : LocalAddCharData F) (s : ℂ) :
    Factor

/-- Well-definedness on isomorphism classes. -/
axiom datum_iso {ρ : Representation ℂ (GroupN F b) V}
    {σ : Representation ℂ (GroupN F b) W} (e : Representation.Equiv ρ σ)
    (ψ : LocalAddCharData F) (s : ℂ) : datum ρ ψ s = datum σ ψ s

def twistN (ρ : Representation ℂ (GroupN F b) V) (χ : ContinuousQuasiChar F) :
    Representation ℂ (GroupN F b) V where
  toFun g := (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [map_mul,Module.End.mul_apply,smul_smul,mul_comm]

def halfWeight (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : ℕ) : ℝ :=
  (residueCard F : ℝ) ^ (-((b-1 : ℕ) : ℝ) / 2)

section

variable [MeasurableSpace (GroupN F b)] [hBorel : BorelSpace (GroupN F b)]
  (μ : Measure (GroupN F b)) [hμ : μ.IsHaarMeasure]

theorem hermite_le (q n k : ℕ) (hq : 1 ≤ q) :
    Fintype.card (Hermite q n k) ≤ (k+1)^n * (q^(n-1))^k := by
  induction n generalizing k with
  | zero =>
    rw [← Nat.card_eq_fintype_card, Hermite,Nat.card_eq_fintype_card,Fintype.card_fin]
    split <;> simp
  | succ n ih =>
    rw [hermite_card,Nat.add_sub_cancel]
    calc
      _ ≤ ∑ _j ∈ Finset.range (k+1), (k+1)^n * (q^n)^k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have he : Fintype.card (Hermite q n (k-j)) ≤
            (k+1)^n * (q^n)^(k-j) := by
          refine (ih (k-j)).trans ?_
          gcongr <;> omega
        apply (Nat.mul_le_mul_left _ he).trans
        rw [← pow_mul,Nat.mul_comm j n,pow_mul,mul_left_comm,← pow_add,Nat.add_sub_of_le hj']
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,smul_eq_mul,pow_succ (k+1)]
        ring

theorem cartan_bound (h : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, μ (shell F b k) ≠ ⊤ ∧
      μ.real (shell F b k) * (halfWeight F b ^ k) ^ 2 ≤ C * ((k : ℝ) + 1) ^ b := by
  obtain ⟨C,hC,hvol⟩ := cartan_volume μ h
  refine ⟨C,hC.le,fun k => ⟨(hvol k).2.1,?_⟩⟩
  let q := (residueCard F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_lt_residueCard F))
  have hs : (halfWeight F b)^2 = (q^(b-1))⁻¹ := by
    rw [halfWeight, ← Real.rpow_mul_natCast hq.le]
    rw [show -((b-1 : ℕ):ℝ) / 2 * ((2 : ℕ):ℝ) = -((b-1 : ℕ):ℝ) by norm_num,
      Real.rpow_neg hq.le,Real.rpow_natCast]
  have hm : (Fintype.card (Hermite (residueCard F) b k) : ℝ) ≤
      ((k : ℝ)+1)^b * (q^(b-1))^k := by
    unfold q
    exact_mod_cast hermite_le _ b k (one_lt_residueCard F).le
  rw [(hvol k).2.2,← pow_mul,mul_comm k 2,pow_mul,hs,inv_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le)
    (by positivity : 0 ≤ ((q^(b-1))^k)⁻¹)).trans_eq
  field_simp

end

def Coefficient (ρ : Representation ℂ (GroupN F b) V) (f : GroupN F b → ℂ) : Prop :=
  IsCoefficient F b ρ f ∨ IsCoefficient F b ρ (fun g => f g⁻¹)

/-- Scalar matrices acting on the left. -/
def central (b : ℕ) : Fˣ →* GroupN F b :=
  Units.map (algebraMap F (Mat F b)).toMonoidHom

/-- A domain modulo the centre, retaining the compact scalar units.
On each central orbit the allowed scalars form a single coset of Oˣ. -/
def ModCenterDomain (D : Set (GroupN F b)) : Prop :=
  ∀ g : GroupN F b, ∃ m : ℤ, ∀ t : Fˣ, central b t * g ∈ D ↔ unitOrder F t = m

/-- Classical square integrability modulo the centre of the untwisted
Steinberg representation and its contragredient (Zelevinsky, §9).
Equivalently one integrates over a measurable domain retaining the compact
central units. Only finiteness enters here. -/
axiom square_integrable_mod_center [MeasurableSpace (GroupN F b)]
    (μ : Measure (GroupN F b)) [BorelSpace (GroupN F b)] [μ.IsHaarMeasure]
    (hb : 0 < b) (f : GroupN F b → ℂ)
    (hf : Coefficient (Steinberg.rep F b) f) (D : Set (GroupN F b))
    (hm : MeasurableSet D) (hd : ModCenterDomain D) :
    IntegrableOn (fun g => ‖f g‖ ^ 2) D μ

theorem coefficient_central (f : GroupN F b → ℂ)
    (hf : Coefficient (Steinberg.rep F b) f) (t : Fˣ) (g : GroupN F b) :
    f (central b t * g) = f g := by
  have hs (u : Fˣ) (v : Steinberg.space F b) :
      Steinberg.rep F b (central b u) v = v := Steinberg.scalar F b u v
  rcases hf with ⟨v,l,h,_⟩ | ⟨v,l,h,_⟩
  · rw [h,h g,map_mul,Module.End.mul_apply,hs]
  · have h' (x) : f x = l (Steinberg.rep F b x⁻¹ v) := by simpa using h x⁻¹
    rw [h',h' g,mul_inv_rev,← map_inv,map_mul,Module.End.mul_apply,hs]

def degree (g : GroupN F b) : ℤ := unitOrder F (Matrix.GeneralLinearGroup.det g)

theorem degree_ord (g : GroupN F b) : ord F g.val.det = ↑(degree g) :=
  ord_coe_eq_unitOrder F (Matrix.GeneralLinearGroup.det g)

theorem degree_central (t : Fˣ) (g : GroupN F b) :
    degree (central b t * g) = degree g + b * unitOrder F t := by
  apply WithTop.coe_injective (α := ℤ)
  rw [← degree_ord]
  change ord F ((algebraMap F (Mat F b) (t : F)) * g.val).det = _
  rw [Matrix.det_mul, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin, ord_mul, ord_pow, ord_coe_eq_unitOrder, degree_ord,
    ← WithTop.coe_nsmul, nsmul_eq_mul, add_comm, WithTop.coe_add]

/-- A strip of width equal to the rank gives a fundamental domain. -/
def strip (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : ℕ) : Set (GroupN F b) :=
  {g | 0 ≤ degree g ∧ degree g < b}

theorem strip_measurable [MeasurableSpace (GroupN F b)] [BorelSpace (GroupN F b)] :
    MeasurableSet (strip F b) := by
  have he : strip F b =
      (fun g : GroupN F b => g.val.det) ⁻¹'
        ((lattice F 0 : Set F) \ (lattice F b : Set F)) := by
    ext g
    simp only [strip, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe,
      mem_lattice, degree_ord, WithTop.coe_le_coe, not_le]
  rw [he]
  exact (((lattice_isOpen F 0).sdiff (Column.closed_lattice b)).preimage
    Units.continuous_val.matrix_det).measurableSet

theorem mem_strip_iff (hb : 0 < b) (t : Fˣ) (g : GroupN F b) :
    central b t * g ∈ strip F b ↔ unitOrder F t = -(degree g / b) := by
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  simp only [strip, Set.mem_setOf_eq, degree_central]
  constructor
  · rintro ⟨h,h'⟩
    have he := Int.ediv_eq_zero_of_lt h h'
    rw [Int.add_mul_ediv_left _ _ hb'.ne'] at he
    omega
  · intro he
    rw [he, mul_neg, ← sub_eq_add_neg, ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hb'.ne',Int.emod_lt_of_pos _ hb'⟩

theorem strip_domain (hb : 0 < b) : ModCenterDomain (strip F b) :=
  fun g => ⟨-(degree g / b),fun t => mem_strip_iff hb t g⟩

theorem translate_shell (hb : 0 < b) (k : ℕ) :
    ∃ t : Fˣ, shell F b k ⊆ (fun g => central b t * g) ⁻¹' strip F b := by
  obtain ⟨a,ha⟩ := exists_ord_eq F (-((k : ℤ) / b))
  let t : Fˣ := Units.mk0 a ((ord_ne_top_iff F).mp (by rw [ha]; exact WithTop.coe_ne_top))
  refine ⟨t,fun g hg => (mem_strip_iff hb t g).mpr ?_⟩
  have hd : degree g = k := WithTop.coe_injective (α := ℤ) ((degree_ord g).symm.trans hg.2)
  rw [hd]
  exact WithTop.coe_injective (α := ℤ) ((ord_coe_eq_unitOrder F t).symm.trans ha)

/-- The same L² bound works on all determinant shells by translation
into the strip. The L¹ assertion follows from finite shell volume. -/
theorem square_integrable [MeasurableSpace (GroupN F b)]
    (μ : Measure (GroupN F b)) [BorelSpace (GroupN F b)] [μ.IsHaarMeasure]
    (hb : 0 < b) (f : GroupN F b → ℂ)
    (hf : Coefficient (Steinberg.rep F b) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, IntegrableOn (fun g => ‖f g‖) (shell F b k) μ ∧
      IntegrableOn (fun g => ‖f g‖ ^ 2) (shell F b k) μ ∧
      (∫ g in shell F b k, ‖f g‖ ^ 2 ∂μ) ≤ C := by
  have h := square_integrable_mod_center μ hb f hf (strip F b) strip_measurable (strip_domain hb)
  obtain ⟨_,_,hvol⟩ := cartan_volume μ hb
  refine ⟨∫ g in strip F b, ‖f g‖ ^ 2 ∂μ,integral_nonneg (fun g => sq_nonneg _),
    fun k => ?_⟩
  obtain ⟨t,ht⟩ := translate_shell (F := F) hb k
  let e := fun g => central b t * g
  have he : MeasurableEmbedding e := (MeasurableEquiv.mulLeft (central b t)).measurableEmbedding
  have hp := (measurePreserving_mul_left μ (central b t)).restrict_preimage_emb he (strip F b)
  have hi : IntegrableOn (fun g => ‖f g‖ ^ 2) (e ⁻¹' strip F b) μ := by
    have h' := (hp.integrable_comp_emb he).mpr h
    simpa only [IntegrableOn,e,Function.comp_def, coefficient_central f hf] using h'
  have hs := hi.mono_set ht
  refine ⟨?_,hs,?_⟩
  · have h1 : IntegrableOn (fun _ => (1 : ℝ)) (shell F b k) μ :=
      integrableOn_const (hvol k).2.1
    apply (h1.add hs).mono'
    · simpa only [Real.sqrt_sq (norm_nonneg _)] using
        Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro g
      simp only [Real.norm_eq_abs,abs_norm,Pi.add_apply]
      nlinarith [sq_nonneg (‖f g‖ - 1)]
  · apply (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun g => sq_nonneg _))
      (Filter.Eventually.of_forall (fun _ hg => ht hg))).trans_eq
    simpa only [coefficient_central f hf] using hp.integral_comp he (fun g => ‖f g‖ ^ 2)

variable [MeasurableSpace (GroupN F b)] [hBorel : BorelSpace (GroupN F b)]
  (μ : Measure (GroupN F b)) [hμ : μ.IsHaarMeasure]

def mass (f : GroupN F b → ℂ) (k : ℕ) : ℝ :=
  (∫ g in shell F b k, ‖f g‖ ∂μ) * halfWeight F b ^ k

theorem mass_summable (hb : 0 < b) (f : GroupN F b → ℂ)
    (hf : Coefficient (Steinberg.rep F b) f) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun k => mass μ f k * r ^ k := by
  obtain ⟨C,_,hv⟩ := cartan_bound μ hb
  obtain ⟨B,hB,hs⟩ := square_integrable μ hb f hf
  have hw : 0 ≤ halfWeight F b := by unfold halfWeight; positivity
  apply summable_polynomial (C := B + C) (b := b) _ _ hr hr'
  · intro k
    exact mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (pow_nonneg hw k)
  intro k
  obtain ⟨hi,hi',hs'⟩ := hs k
  obtain ⟨hm,hv'⟩ := hv k
  let a := halfWeight F b ^ k
  have hc : IntegrableOn (fun _ => a^2) (shell F b k) μ := integrableOn_const hm
  have h := integral_mono (hi.integrable.mul_const a) (hi'.integrable.add hc.integrable)
    (show (fun g => ‖f g‖ * a) ≤ (fun g => ‖f g‖ ^ 2) + (fun _ => a ^ 2) from by
      intro g
      change ‖f g‖ * a ≤ ‖f g‖ ^ 2 + a ^ 2
      nlinarith [sq_nonneg (‖f g‖ - a),sq_nonneg (‖f g‖ + a)])
  simp only [Pi.add_apply] at h
  rw [integral_mul_const,integral_add hi' hc,setIntegral_const,smul_eq_mul] at h
  rw [add_mul]
  exact h.trans (add_le_add (hs'.trans (le_mul_of_one_le_right hB
    (one_le_pow₀ (by simp)))) hv')

/-- Local Godement–Jacquet fractional-ideal theorem (Theorem 3.3),
applied to a putative pole of a twist. If all absolute series converge
there, no matrix-coefficient integral has a pole there. Dilating the
test to integral matrices changes the integral by a Laurent monomial,
and a compact test is bounded. The dual variable is `1/(qX)`. -/
axiom pole_obstruction (μ : Measure (GroupN F b)) [BorelSpace (GroupN F b)]
    [μ.IsHaarMeasure] (hb : 0 < b) (ρ : Representation ℂ (GroupN F b) V)
    (hi : ρ.IsIrreducible) (hs : IsSmooth F b ρ)
    (χ : ContinuousQuasiChar F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    let D := datum (twistN ρ χ) ψ s
    (∀ r ∈ D.roots, ∃ f, Coefficient ρ f ∧
      ¬ Summable fun k => mass μ f k * (‖(χ π : ℂ)‖ / ‖r‖) ^ k) ∧
    ∀ r ∈ D.dual, ∃ f, Coefficient ρ f ∧
      ¬ Summable fun k => mass μ f k * (‖r‖ / (residueCard F * ‖(χ π : ℂ)‖)) ^ k

/-- Zelevinsky, §9, irreducibility of the Steinberg quotient. -/
axiom steinberg_irreducible (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : ℕ) (hb : 0 < b) :
    (Steinberg.rep F b).IsIrreducible

omit [MeasurableSpace (GroupN F b)] [BorelSpace (GroupN F b)] in
theorem steinberg_smooth : IsSmooth F b (Steinberg.rep F b) := by
  intro v
  let K : Subgroup (GroupN F b) :=
    { carrier := {g | Steinberg.rep F b g v = v}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change Steinberg.rep F b x v = v at hx
        change Steinberg.rep F b y v = v at hy
        simp [Module.End.mul_apply,hx,hy]
      inv_mem' := by
        intro x hx
        change Steinberg.rep F b x v = v at hx
        change Steinberg.rep F b x⁻¹ v = v
        calc
          _ = Steinberg.rep F b x⁻¹ (Steinberg.rep F b x v) := by rw [hx]
          _ = _ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel,map_one]; rfl }
  exact K.isOpen_of_mem_nhds (g := 1) (Steinberg.smooth F b v)

include μ in
theorem steinberg_bounds (hb : 0 < b) (χ : ContinuousQuasiChar F) (π : Fˣ)
    (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    let D := datum (twistN (Steinberg.rep F b) χ) ψ s
    (∀ r ∈ D.roots, ‖r‖ ≤ ‖(χ π : ℂ)‖) ∧ ∀ r ∈ D.dual, ‖(χ π : ℂ)‖ < ‖r‖ := by
  obtain ⟨hp,hd⟩ := pole_obstruction μ hb _ (steinberg_irreducible F b hb)
    steinberg_smooth χ π hπ ψ s
  have hχ := norm_pos_iff.mpr (χ π).ne_zero
  have hq : 1 < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard F
  have hχ' := lt_mul_of_one_lt_left hχ hq
  constructor
  · intro r hr
    obtain ⟨f,hf,hn⟩ := hp _ hr
    by_contra! h
    exact hn (mass_summable μ hb _ hf _ (by positivity)
      ((div_lt_one (hχ.trans h)).mpr h))
  · intro r hr
    obtain ⟨f,hf,hn⟩ := hd _ hr
    by_contra! h
    exact hn (mass_summable μ hb _ hf _ (by positivity)
      ((div_lt_one (hχ.trans hχ')).mpr (h.trans_lt hχ')))

end
end GL3LLC.Full.LocalStandard

