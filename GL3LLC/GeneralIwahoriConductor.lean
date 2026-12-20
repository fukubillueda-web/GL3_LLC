import GL3LLC.GeneralIwahoriFourier
import GL3LLC.GeneralShellBound
import GL3LLC.NormalizedAdditiveExistence
import GL3LLC.Section17ClassicalDepth

/-!
# Fixed vectors and conductor in arbitrary rank

Use the classical functional equation with the original integral on
the determinant-unit shell. In the region of absolute convergence
of the dual integral write z = q^(s−(n+1)/2). A matrix of determinant
order b contributes z^b. Since both standard L-factors are one,
the dual integral is a constant times z^(−Sw) times the original
integral. We calculate the latter, the support of the former, and
the resulting bound or equality.
-/

open LanglandsFirstMainLemma MeasureTheory

namespace GL3LLC.GeneralIwahori

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GroupN F n) V)

/-- Vanishing of the standard maximal-parabolic Jacquet modules. -/
def IsCuspidal : Prop :=
  ∀ r : ℕ, 0 < r → r < n →
    Submodule.span ℂ {w | ∃ g : GroupN F n,
      (∀ i j : Fin n, ¬ (i.val < r ∧ r ≤ j.val) → g.val i j = (1 : Mat F n) i j) ∧
      ∃ v : V, w = ρ g v - v} = ⊤

structure Supercuspidal : Prop where
  smooth : IsSmooth F n ρ
  irreducible : Representation.IsIrreducible ρ
  cuspidal : IsCuspidal F n ρ

/-- Standard conductor exponent a(π) of a supercuspidal representation,
as in Bushnell–Henniart, §1.2. -/
axiom conductor (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GroupN F n) V) : ℕ

/-- The standard exponent for a character of conductor ideal the maximal
ideal. In rank three use the existing project invariant definitionally. -/
def swan : ℤ :=
  if h : n = 3 then
    (Section17ClassicalDepth.swanConductor F (h ▸ ρ : Representation ℂ (GroupN F 3) V) : ℤ)
  else (conductor F n ρ : ℤ) - n

def detOrder (g : GroupN F n) : ℤ := unitOrder F (Matrix.GeneralLinearGroup.det g)

theorem ord_det (g : GroupN F n) : ord F g.val.det = ↑(detOrder F n g) :=
  ord_coe_eq_unitOrder F (Matrix.GeneralLinearGroup.det g)

section Integrals

/-- Godement–Jacquet for n > 1 with the primal integrand supported on
the determinant-unit shell, in the variable z above. The scalar contains
the shift from q^s to z. All dependence on the test and coefficient
is through the two integrals. -/
axiom functional_equation [MeasurableSpace (Mat F n)] [BorelSpace (Mat F n)]
    [MeasurableSpace (GroupN F n)] [BorelSpace (GroupN F n)] (hn : 1 < n) (hρ : Supercuspidal F n ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (μ : Measure (Mat F n)) (dg : Measure (GroupN F n)) (c : ℂ),
      μ.IsAddHaarMeasure ∧ dg.IsHaarMeasure ∧ SelfDual F n ψ μ ∧ c ≠ 0 ∧
      ∀ (Φ : Mat F n → ℂ) (f : GroupN F n → ℂ),
        Schwartz F n Φ → IsCoefficient F n ρ f →
        let Z := fun g : GroupN F n => Φ g.val * f g
        let Z' := fun g : GroupN F n => fourier F n ψ μ Φ g.val * f g⁻¹
        (∀ g, Z g ≠ 0 → detOrder F n g = 0) → Integrable Z dg →
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z < δ →
          Integrable (fun g => Z' g * (z : ℂ) ^ detOrder F n g) dg ∧
          (∫ g, Z' g * (z : ℂ) ^ detOrder F n g ∂dg) =
            c * (∫ g, Z g ∂dg) * (z : ℂ) ^ (-(swan F n ρ))

theorem primal [MeasurableSpace (GroupN F n)] [BorelSpace (GroupN F n)]
    (dg : Measure (GroupN F n)) [dg.IsHaarMeasure]
    (ψ : LocalAddCharData F) (N : ℤ) (hn : 0 < N) (β : Mat F n)
    (f : GroupN F n → ℂ) (hf : LinearPhase F n ψ β N hn f) :
    let Z := fun g : GroupN F n => test F n ψ N 1 β g.val * f g
    (∀ g, Z g ≠ 0 → detOrder F n g = 0) ∧ Integrable Z dg ∧ (∫ g, Z g ∂dg) ≠ 0 := by
  intro Z
  let S := (U F n N hn : Set (GroupN F n))
  have hm : MeasurableSet S := (isOpen_U F n N hn).measurableSet
  have ht : dg S < ⊤ := (isCompact_U F n N hn).measure_lt_top
  have he : Z = S.indicator (fun _ => 1) := by
    funext g
    by_cases hg : g ∈ U F n N hn
    · rw [Set.indicator_of_mem (show g ∈ S from hg)]
      unfold Z
      rw [test, if_pos ((mem_U F n N hn g).mp hg), LinearPhase.on_U F n hf hg,
        Matrix.trace_mul_comm, ← Units.val_mul, ← ContinuousAddChar.map_add_eq_mul,
        neg_add_cancel]
      exact congrArg Units.val ψ.character.toAddChar.map_zero_eq_one
    · rw [Set.indicator_of_notMem (show g ∉ S from hg)]
      rw [mem_U] at hg
      simp [Z,test,hg]
  rw [he]
  refine ⟨?_,(integrable_indicator_iff hm).mpr (integrableOn_const ht.ne),?_⟩
  · intro g hg
    have h : g ∈ S := by_contra fun h => hg (Set.indicator_of_notMem h _)
    have ho := ord_det_of_mem_U F n (show g ∈ U F n N hn from h)
    rwa [ord_det, WithTop.coe_eq_zero] at ho
  · have hp : dg.real S ≠ 0 := by
      rw [Measure.real_def, ENNReal.toReal_ne_zero]
      exact ⟨((isOpen_U F n N hn).measure_pos dg ⟨1,(U F n N hn).one_mem⟩).ne',ht.ne⟩
    rw [integral_indicator_const _ hm,Complex.real_smul,mul_one]
    exact Complex.ofReal_ne_zero.mpr hp

end Integrals

/-- The determinant orders on the Fourier support control the exponent.
The second assertion only needs the order to be constant there. -/
theorem support_exponent (hn : 1 < n) (hρ : Supercuspidal F n ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (N : ℤ) (hN : 0 < N) (β : Mat F n) (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F n N hN, ρ u v = (ψ.character (β * (u.val - 1)).trace : ℂ) • v)
    (r : ℤ) :
    ((∀ g : GroupN F n, InIwahoriPower F n (1-N) (g.val-β) → r ≤ detOrder F n g) →
      r ≤ -swan F n ρ) ∧
    ((∀ g : GroupN F n, InIwahoriPower F n (1-N) (g.val-β) → detOrder F n g = r) →
      r = -swan F n ρ) := by
  letI : NeZero n := ⟨by omega⟩
  letI : MeasurableSpace (Mat F n) := borel _
  letI : BorelSpace (Mat F n) := ⟨rfl⟩
  letI : MeasurableSpace (GroupN F n) := borel _
  letI : BorelSpace (GroupN F n) := ⟨rfl⟩
  obtain ⟨f,hf,hcoeff⟩ := exists_coefficient F n ρ hρ.smooth ψ hψ N hN β v hv heig
  obtain ⟨μ,dg,c,hμ,hdg,_,hc,eq⟩ := functional_equation F n ρ hn hρ ψ hψ
  let Φ := test F n ψ N 1 β
  let D := fun g : GroupN F n => fourier F n ψ μ Φ g.val * f g⁻¹
  obtain ⟨hZ,hi,hne⟩ := primal F n dg ψ N hN β f hf
  have he := eq Φ f (test_schwartz F n ψ hψ N 1 β) hcoeff hZ hi
  have hs (g : GroupN F n) (hg : D g ≠ 0) : InIwahoriPower F n (1-N) (g.val-β) := by
    by_contra h
    apply hg
    unfold D Φ
    rw [fourier_test F n ψ hψ μ,if_neg h,zero_mul]
  exact ⟨fun h => shell_lower dg D (detOrder F n) _ _ (mul_ne_zero hc hne) he r
      (fun g hg => h g (hs g hg)),
    fun h => shell_exact dg D (detOrder F n) _ _ (mul_ne_zero hc hne) he r
      (fun g hg => h g (hs g hg))⟩

/-- First assertion of lem:Iwahori-fixed-conductor. -/
theorem fixed_bound (hn : 1 < n) (hρ : Supercuspidal F n ρ)
    (j : ℤ) (hj : 0 < j) (v : V) (hv : v ≠ 0)
    (hfix : ∀ u ∈ U F n j hj, ρ u v = v) :
    swan F n ρ ≤ j - 1 := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have heig : ∀ u ∈ U F n j hj, ρ u v =
      (ψ.character ((0 : Mat F n) * (u.val - 1)).trace : ℂ) • v := by
    intro g hg
    rw [hfix g hg,zero_mul,Matrix.trace_zero,
      show ψ.character 0 = 1 from ψ.character.toAddChar.map_zero_eq_one,
      Units.val_one,one_smul]
  have hs := (support_exponent F n ρ hn hρ ψ hψ j hj 0 v hv heig (1-j)).1
  suffices 1-j ≤ -swan F n ρ by omega
  apply hs
  intro g hg
  rw [sub_zero] at hg
  have hd := det_mem_lattice F n hg
  rwa [mem_lattice,ord_det,WithTop.coe_le_coe] at hd

/-- Second assertion. An occurring trace character with shift −m
gives equality, including the case of non-coprime m and n. -/
theorem phase_equality_unit (hn : 1 < n) (hρ : Supercuspidal F n ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m N : ℤ) (hN : 0 < N) (hmN : N ≤ m)
    (β : GroupN F n) (hshift : ∀ b : ℤ, β.val.mulVec '' chain F n b = chain F n (b-m))
    (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F n N hN, ρ u v = (ψ.character (β.val * (u.val - 1)).trace : ℂ) • v) :
    swan F n ρ = m := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨hβ,hi⟩ := (shift_iff F n (-m) β).mp hshift
  rw [neg_neg] at hi
  have hs := (support_exponent F n ρ hn hρ ψ hψ N hN β.val v hv heig (-m)).2
  suffices -m = -swan F n ρ by omega
  apply hs
  intro g hg
  have hd := shifted_det_order F n m N hmN β hβ hi g.val hg
  rwa [ord_det,WithTop.coe_eq_coe] at hd

/-- The shift hypothesis already implies invertibility. -/
theorem shift_unit (m : ℤ) (β : Mat F n)
    (hshift : ∀ b : ℤ, β.mulVec '' chain F n b = chain F n (b-m)) :
    IsUnit β := by
  have hp (j : Fin n) : ∃ v : Fin n → F, β.mulVec v = (1 : Mat F n).col j := by
    have h : (1 : Mat F n).col j ∈ chain F n (m-m) := by
      intro i
      have h0 : ((m-m+(i.val : ℤ)) / (n : ℤ)) = 0 := by
        rw [sub_self,zero_add]
        exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [h0]
      change (1 : Mat F n) i j ∈ lattice F 0
      rw [Matrix.one_apply]
      split <;> simp
    rw [← hshift] at h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose v hv using hp
  let B : Mat F n := Matrix.of (fun i j => v j i)
  have hb : β * B = 1 := by
    ext i j
    exact congrFun (hv j) i
  exact ⟨⟨β,B,hb,mul_eq_one_comm.mp hb⟩,rfl⟩

/-- Matrix version with no invertibility or coprimality assumption.
Occurrence already suffices wherever N ≤ m. -/
theorem phase_equality (hn : 1 < n) (hρ : Supercuspidal F n ρ)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (m N : ℤ) (hN : 0 < N) (hmN : N ≤ m)
    (β : Mat F n) (hshift : ∀ b : ℤ, β.mulVec '' chain F n b = chain F n (b-m))
    (v : V) (hv : v ≠ 0)
    (heig : ∀ u ∈ U F n N hN, ρ u v = (ψ.character (β * (u.val - 1)).trace : ℂ) • v) :
    swan F n ρ = m := by
  obtain ⟨g,rfl⟩ := shift_unit F n m β hshift
  exact phase_equality_unit F n ρ hn hρ ψ hψ m N hN hmN g hshift v hv heig

section Three

open Section17Supercuspidal Section17ClassicalDepth Section17IwahoriFixedGroup
open Section17IwahoriFixedVector Section17DeterminantDepth

variable (τ : Representation ℂ (GroupN F 3) V)

theorem supercuspidal_three (hτ : IsSupercuspidal τ) : Supercuspidal F 3 τ := by
  refine ⟨?_,hτ.irreducible,?_⟩
  · intro v
    obtain ⟨a,ha,hfix⟩ := hτ.smooth v
    let r : ℤ := 3 * (a : ℤ)
    have hr : 0 < r := by unfold r; omega
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    change τ g v = v at hg
    refine ⟨(fun h : GroupN F 3 => g⁻¹ * h) ⁻¹' (U F 3 r hr : Set (GroupN F 3)), ?_,
      (isOpen_U F 3 r hr).preimage (continuous_const.mul continuous_id), ?_⟩
    · intro h hh
      have hm := (mem_U F 3 r hr _).mp (show g⁻¹ * h ∈ U F 3 r hr from hh)
      have he : HasEntryDepth F a ((g⁻¹ * h).val - 1) := by
        intro i j
        exact lattice_antitone F (by unfold entryDepth r; omega) (hm i j)
      have heq : oneAddGL F ha _ he = g⁻¹ * h := by
        apply Units.ext
        rw [coe_oneAddGL, add_sub_cancel]
      have hs := hfix _ he
      rw [heq] at hs
      have hv := congrArg (τ g) hs
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left,hg] at hv
      exact hv
    · simpa only [Set.mem_preimage,inv_mul_cancel,SetLike.mem_coe] using (U F 3 r hr).one_mem
  · intro r hr hr'
    rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
    · exact hτ.cuspidal.1
    · exact hτ.cuspidal.2

/-- The analytic bound applied to the fixed-vector predicate and the
Swan conductor used in the rank-three lowering argument. -/
theorem fixed_bound_three (hτ : IsSupercuspidal τ) (j : ℕ) (hj : 0 < j)
    (hfixed : ∃ v : V, v ≠ 0 ∧ IsFixedByIwahoriPower F τ (j : ℤ) v) :
    swanConductor F τ ≤ j - 1 := by
  obtain ⟨v,hv,hfix⟩ := hfixed
  have hj' : (0 : ℤ) < j := by omega
  have h : ∀ u ∈ U F 3 j hj', τ u v = v := by
    intro u hu
    apply hfix
    intro i l
    rw [show Section17IwahoriPowers.entryDepth j i l = entryDepth j i l by
      unfold Section17IwahoriPowers.entryDepth entryDepth
      omega]
    exact (mem_U F 3 j hj' _).mp hu i l
  have hb := fixed_bound F 3 τ (by decide) (supercuspidal_three F τ hτ) j hj' v hv h
  change (swanConductor F τ : ℤ) ≤ (j : ℤ) - 1 at hb
  omega

end Three

end
end GL3LLC.GeneralIwahori
