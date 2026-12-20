import GL3LLC.CubicEmbeddingConjugacy
import GL3LLC.TorusEigenspace
import GL3LLC.DeepNormalForm
import GL3LLC.Section17AutomorphicLoweringActual

/-!
# From the raw deep eigenvector to minimal cubic simple characters

At Swan level prime to three, ramification and degree follow from the
classical numerical formulas. The existing deep vector is translated
into the regular basis, and the finite-dimensional space of vectors
of this weight contains a simultaneous eigenvector for the principal
units. This recovers an occurring character on the whole of H¹.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open AutomorphicCubic GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open IwahoriUnits CompactLineCriterion ClassicalIntertwining IwahoriTopology
open Section17ClassicalDepth Section17Supercuspidal Section17ClassicalSimpleTypes
open Section17SimpleTypeRamification Section17StratumConjugation Section17ActualSelfTwists

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (ψ : LocalAddCharData F)
  (hψ : ψ.conductor = -1)

/-- In degree three, a threefold unramified stabilizer forces Swan level
divisible by three. Thus a prime-to-three Swan level forces a totally
ramified cubic parameter of that same level. -/
theorem ramification (D : SimpleTypeData F ρ ψ.character)
    (hp : ¬ 3 ∣ swanConductor F ρ) :
    ramificationIndex F D.E = 3 ∧ Module.finrank F D.E = 3 ∧
    residueDegree F D.E = 1 ∧ D.n = swanConductor F ρ ∧ 0 < swanConductor F ρ := by
  apply totally_ramified_of_selftwist_number_ne_three F ρ ψ.character D
  intro ht
  have he := D.selftwist_formula
  rw [ht] at he
  have he' : ramificationIndex F D.E = 1 := by omega
  exact hp ⟨D.n, by simpa only [he', mul_one] using D.swan_formula⟩

private theorem translate (r : ℤ) (T : Group3 F) (hT : InIwahoriPower F 0 T.val)
    (hi : InIwahoriPower F 0 (T⁻¹).val)
    (B : Mat F) (v : V) (hv : v ≠ 0)
    (hact : ∀ g : Group3 F, InIwahoriPower F r (g.val - 1) →
      ρ g v = (ψ.character ((T.val * B * (T⁻¹).val) * (g.val-1)).trace : ℂ) • v) :
    ∃ u : V, u ≠ 0 ∧ ∀ g : Group3 F, InIwahoriPower F r (g.val - 1) →
      ρ g u = (ψ.character (B * (g.val-1)).trace : ℂ) • u := by
  refine ⟨ρ T⁻¹ v, inverse_translate_ne_zero F ρ T v hv, ?_⟩
  intro g hg
  have hmem : InIwahoriPower F r ((T * g * T⁻¹).val - 1) := by
    have heq : (T * g * T⁻¹).val - 1 = T.val * (g.val - 1) * (T⁻¹).val := by
      simp [Units.val_mul, mul_sub, sub_mul, mul_assoc]
    rw [heq]
    simpa only [zero_add, add_zero] using
      IwahoriTraceDual.mul_mem F (IwahoriTraceDual.mul_mem F hT hg) hi
  have ha := hact _ hmem
  rw [trace_parameter_conjugation F T g] at ha
  have hc : (T⁻¹).val * (T.val * B * (T⁻¹).val) * T.val = B := by
    simp [mul_assoc]
  rw [hc] at ha
  rw [representation_conjugation_intertwining F ρ T g v, ha, map_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The prescribed scalar on a nonzero weight vector is multiplicative. -/
private theorem character_of_vector (K : Subgroup (Group3 F)) (f : K → ℂˣ)
    (v : V) (hv : v ≠ 0) (hvf : ∀ g : K, ρ g.val v = (f g : ℂ) • v) :
    ∃ χ : K →* ℂˣ, (∀ g : K, χ g = f g) ∧ Occurs ρ K χ := by
  have hm : ∀ a b : K, f (a*b) = f a * f b := by
    intro a b
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (f (a*b) : ℂ) • v = ((f a * f b : ℂˣ) : ℂ) • v
    rw [← hvf, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hvf, map_smul, hvf,
      Units.val_mul, smul_smul, mul_comm (f b : ℂ)]
  have h1 : f 1 = 1 := by
    have h := hm 1 1
    rw [one_mul] at h
    exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← h, mul_one])
  exact ⟨⟨⟨f, h1⟩, hm⟩, fun _ => rfl, v, hv, hvf⟩

section Deep
variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (m : ℕ) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (hρ : IsSupercuspidal ρ)

local notation "J₀" => U F ((m / 2 + 1 : ℕ) : ℤ) (Int.natCast_pos.mpr (Nat.succ_pos _))
local notation "B₀" => emb F E hdeg hres pi hpi β

include hρ hψ hβ in
private theorem finite_deep_space (χ : J₀ →* ℂˣ)
    (hχ : ∀ g : J₀, χ g = ψ.character (B₀ * (g.val.val - 1)).trace) :
    FiniteDimensional ℂ (weightSpace ρ J₀ χ) := by
  let K := U F ((m : ℤ) + 1) (by omega)
  letI := admissible F ρ hρ K (isCompact_U F _ _) (isOpen_U F _ _)
  apply Submodule.finiteDimensional_of_le (S₂ := weightSpace ρ K 1)
  intro v hv k
  have hu : k.val ∈ J₀ := U_antitone F _ _ (by omega) k.property
  have hact : ρ k.val v = (χ ⟨k.val,hu⟩ : ℂ) • v := hv ⟨k.val,hu⟩
  have hz : χ ⟨k.val,hu⟩ = 1 := by
    rw [hχ]
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    have hb : InIwahoriPower F (-(m : ℤ)) B₀ :=
      (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
    have hx := (mem_U F ((m : ℤ) + 1) (by omega) k.val).mp k.property
    exact lattice_antitone F (by omega)
      (IwahoriTraceDual.trace_mem F (IwahoriTraceDual.mul_mem F hb hx))
  rw [hz] at hact
  exact hact

include hρ hψ hβ in
theorem occurs_simple_of_deep (v : V) (hv : v ≠ 0)
    (hact : ∀ g : Group3 F, InIwahoriPower F ((m / 2 + 1 : ℕ) : ℤ) (g.val - 1) →
      ρ g v = (ψ.character (B₀ * (g.val-1)).trace : ℂ) • v) :
    ∃ θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ,
      Simple F E hdeg hres pi hpi m ψ β θ ∧ Occurs ρ _ θ := by
  let f : J₀ → ℂˣ := fun g => ψ.character (B₀ * (g.val.val-1)).trace
  obtain ⟨χ, hχ, hocc⟩ := character_of_vector F ρ J₀ f v hv
    (fun g => hact g.val ((mem_U F _ _ g.val).mp g.property))
  have hfd := finite_deep_space F ρ ψ hψ E hdeg hres pi hpi m β hβ hρ χ hχ
  let e := (embUnit F E hdeg hres pi hpi).comp (unitFiltration E 1).subtype
  have hnorm : ∀ t, ∀ g ∈ J₀, e t * g * (e t)⁻¹ ∈ J₀ :=
    fun t => embUnit_conj_U F E hdeg hres pi hpi _ _ t.val
  have hinv (t) (k : J₀) : χ ⟨e t * k.val * (e t)⁻¹, hnorm t _ k.property⟩ = χ k := by
    rw [hχ, hχ]
    exact congrArg ψ.character (trace_embUnit_conj_sub_one F E hdeg hres pi hpi β t.val k.val)
  obtain ⟨θ, hθ, ho⟩ := TorusProduct.exists_occurring e J₀ hnorm χ hinv ρ hocc hfd
  exact ⟨θ, fun g hg => (hθ ⟨g,hg⟩).trans (hχ ⟨g,hg⟩), ho⟩

end Deep

variable (m : ℕ) (hρ : IsSupercuspidal ρ)
include hρ hψ

private theorem occurs_of_basis (D : SimpleTypeData F ρ ψ.character)
    (he : ramificationIndex F D.E = 3)
    (hd : Module.finrank F D.E = 3) (hr : residueDegree F D.E = 1)
    (p : ringOfIntegers D.E) (hu : (ValuativeRel.valuation D.E).IsUniformizer (p : D.E))
    (T : Group3 F) (hT : InIwahoriPower F 0 T.val) (hi : InIwahoriPower F 0 (T⁻¹).val)
    (hc : ∀ x, T.val * emb F D.E hd hr p hu x * (T⁻¹).val =
      conjugatedEmbedding F D.changeOfBasis D.emb x) :
    ∃ A : CubicParameter F D.n, A.IsSimple ψ ∧ Occurs ρ A.H A.θ := by
  obtain ⟨v, hv, hact⟩ := D.ramified_occurrence he
  obtain ⟨hv', hact'⟩ := standardize_occurring_iwahori_eigenvector F _
    ψ.character D.changeOfBasis (D.emb D.beta) ρ v hv hact
  obtain ⟨u, hu', ha⟩ := translate F ρ ψ ((D.n / 2 + 1 : ℕ) : ℤ) T hT hi
    (emb F D.E hd hr p hu D.beta) _ hv' (by
      rw [hc, conjugatedEmbedding_apply]
      exact hact')
  obtain ⟨θ, hs, ho⟩ := occurs_simple_of_deep F ρ ψ hψ D.E hd hr p hu D.n D.beta
    D.beta_order hρ u hu' ha
  exact ⟨{ E := D.E, degree := hd, res := hr, pi := p, uniformizer := hu,
           β := D.beta, order := D.beta_order, θ := θ }, hs, ho⟩

/-- The minimal cubic stratum and occurring simple character come from
the original supercuspidal representation. No adaptedness, separability
or initial choice of a parameter field is required. -/
theorem exists_simple (hsw : swanConductor F ρ = m) (hp : ¬ 3 ∣ m) :
    ∃ A : CubicParameter F m, A.Minimal ∧ A.IsSimple ψ ∧ Occurs ρ A.H A.θ := by
  obtain ⟨D⟩ := exists_simple_type_data F ρ hρ ψ.character (hψ ▸ ψ.isConductor)
  obtain ⟨he, hd, hr, hn, _⟩ := ramification F ρ ψ D (hsw ▸ hp)
  obtain ⟨p, hp'⟩ := exists_ord_eq D.E 1
  let π : ringOfIntegers D.E := ⟨p, (mem_lattice_zero_iff D.E).mp
    (by rw [mem_lattice, hp']; simp)⟩
  have hu : (ValuativeRel.valuation D.E).IsUniformizer (π : D.E) :=
    (ord_eq_one_iff_isUniformizer D.E p).mp hp'
  obtain ⟨T, hT, hi, hc⟩ := CubicEmbeddingConjugacy.exists_conjugator F D.E hd hr π hu
    (conjugatedEmbedding F D.changeOfBasis D.emb)
    (conjugatedEmbedding_radical F D.changeOfBasis D.emb (D.ramified_radical he))
  have ha := occurs_of_basis F ρ ψ hψ hρ D he hd hr π hu T hT hi hc
  rw [hn, hsw] at ha
  obtain ⟨A, hs, ho⟩ := ha
  exact ⟨A, A.minimal hp, hs, ho⟩

variable (hchar : residueCharacteristic F = 3)
include hchar

theorem swan_iff (hp : ¬ 3 ∣ m) :
    swanConductor F ρ = m ↔ ∃ A : CubicParameter F m, A.IsSimple ψ ∧ Occurs ρ A.H A.θ := by
  constructor
  · intro hsw
    obtain ⟨A, _, hs, ho⟩ := exists_simple F ρ ψ hψ m hρ hsw hp
    exact ⟨A, hs, ho⟩
  · rintro ⟨A, hs, ho⟩
    exact A.swan ψ hψ hchar hp hs ρ hρ ho

/-- Adapted presentation and a nonzero fixed vector at the claimed
Iwahori level, for every prime-to-three Swan supercuspidal. -/
theorem minimal_cubic_types (hsw : swanConductor F ρ = m) (hp : ¬ 3 ∣ m) :
    (∃ D : CubicParameter F m, D.Minimal ∧ D.IsAdapted ψ ∧ Occurs ρ D.H D.θ ∧
      ∃! ξ : ContinuousQuasiChar D.E, D.Model ψ ρ ξ) ∧
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U F ((m : ℤ) + 1) (by omega), ρ g v = v := by
  obtain ⟨A, _, hs, ho⟩ := exists_simple F ρ ψ hψ m hρ hsw hp
  obtain ⟨D, _, had, hoc, hmodel⟩ := A.adapted_model ψ hψ hchar hp hs ρ hρ ho
  refine ⟨⟨D, D.minimal hp, had, hoc, hmodel⟩, ?_⟩
  obtain ⟨ξ, ⟨_, I, χ, ht, hi⟩, _⟩ := hmodel
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (h.symm ▸ dvd_zero 3)
  exact adapted_exists_fixed F D.E D.degree D.res D.pi D.uniformizer ψ hψ m hm D.β
    D.order ξ I χ ht hchar ρ hi

end GL3LLC.CubicParameter
