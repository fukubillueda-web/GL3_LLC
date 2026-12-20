import GL3LLC.CubicSourceCongruence
import GL3LLC.BoundaryMatchClass
import GL3LLC.InverseClassDescent
import GL3LLC.BoundaryScaleMatch
import GL3LLC.NormPullbackConstants
import GL3LLC.TameQuadraticPullback
import GL3LLC.TameLambdaFourth
import GL3LLC.BoundaryExtension

/-!
# Descent of the matching identity

We compare all twists by the same procedure. The scalar range uses
the cubic rank-one formula inside the conceptual matrix factor. The
norm computes the inverse refined Swan class on the upper field, and
the injectivity on principal-unit quotients identifies it downstairs.
The independent primary and fourth-power bounds give exact equality.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open LocalWeil CubicComparison CubicInductionConstant ArtinTraceCharacter
open CubicStationaryArithmetic GodementJacquet Section17ClassicalDepth
open CubicSourceGaussian CategoryTheory

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 F) V)
  (ξ : ContinuousQuasiChar A.E)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
  (hmodel : A.Model ψ ρ ξ)
  (R : FDRep ℂ (W F)) (hs : smooth F R) (hi : LocalWeil.Irreducible F R)
  (hw : irreducibleOnWildInertia F R) (hd : Module.finrank ℂ R = 3)
  (hdet : ∀ g, determinantCharacter R g = ξ (A.scalarUnits (recMap F g)))

local notation "G" => GodementJacquet.epsilon
local notation "Wε" => LocalWeil.epsilon
local notation "P" => GodementJacquet.twist
local notation "U" => MonomialInduction.twist

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [IsGalois F T] (ht : ¬ 3 ∣ Module.finrank F T)

local notation "eT" => ramificationIndex F T
local notation "ψT" => traceAddCharData F T ψ
local notation "nT" => Module.finrank F T

include hψ hp hmodel hs hi hw hd hdet ht

set_option maxHeartbeats 1200000 in
/-- A twist descends once its inverse class, conductor and fourth
power of its central factor have been computed upstairs. -/
theorem descend_twist (ν : LocalQuasiCharData F)
    (c : F) (hc : CubicWeil.Linearizes F ψ ν c)
    (x : A.Eˣ) (hx : (x:A.E) = A.β + algebraMap F A.E c)
    (ho : ord A.E (x:A.E) = ((-(S m (ν.conductor-1):ℤ)):WithTop ℤ))
    (Y : FDRep ℂ (W T)) (i : restrict F T (U R (lift F ν.character)) ≅ Y)
    (hsY : smooth T Y) (hiY : LocalWeil.Irreducible T Y)
    (hwY : irreducibleOnWildInertia T Y)
    (hclass : InverseClass T Y ψT
      (Units.map (algebraMap F T).toMonoidHom (normUnits F A.E x)))
    (hsw : LocalWeil.swan T Y = eT * S m (ν.conductor-1))
    (hfour : Wε T Y ψT (1/2) ^ 4 = (G F (P F ρ ν.character) ψ (1/2) ^ 4) ^ nT) :
    let Y := U R (lift F ν.character)
    let r := S m (ν.conductor-1)
    smooth F Y ∧ LocalWeil.Irreducible F Y ∧ irreducibleOnWildInertia F Y ∧
      artinConductor F Y = r+3 ∧ LocalWeil.swan F Y = r ∧
      swanConductor F (P F ρ ν.character) = r ∧
      ∀ z : ℂ, Wε F Y ψ z = G F (P F ρ ν.character) ψ z := by
  let Z := U R (lift F ν.character)
  let r := S m (ν.conductor-1)
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  have hs' : smooth F Z := smooth_twist F R ν.character hs
  have hi' : LocalWeil.Irreducible F Z := CubicWeil.irreducible_twist F R _ hi
  have hw' : irreducibleOnWildInertia F Z := irreducible_wild_twist F R hw _
  have hd' : Module.finrank ℂ Z = 3 := hd
  have hr : 1 < Module.finrank ℂ Z := by rw [hd']; decide
  have hdY : Module.finrank ℂ Y = 3 := (finrank_restrict_iso F T Z Y i).trans hd'
  have hc' := descend_class F T hchar ht ψ hψ Z hs' hi' hw' hd'
    Y hsY hiY hwY hdY i _ hclass
  have hprimary := A.primary_ratio ψ hψ R hs hi hw hd hp ρ ξ hmodel hdet ν c hc x hx ho hc'
  have he := restriction_fourth F T hchar ht ψ hψ Z hs' hw' hr (1/2)
  rw [epsilon_iso T _ Y (smooth_restrict F T Z hs') hsY i, hfour,
    pow_right_comm (Wε F Z ψ (1/2))] at he
  have heq := ThreePrimary.descend ht hprimary
    (by rw [LocalWeil.epsilon_half]; exact Units.ne_zero _) he.symm
  have hsw' : LocalWeil.swan F Z = r :=
    Nat.eq_of_mul_eq_mul_left (ramificationIndex_pos F T)
      ((swan_tame_restriction F T hchar ht ψ hψ Z hs' hw' hr Y hwY i).symm.trans hsw)
  have ha : artinConductor F Z = r+3 := by
    have hp₀ : 0 < r := lt_of_lt_of_le (by omega : 0 < m) (le_max_left _ _)
    rw [swan_of_irreducible F _ hi' hr,hd'] at hsw'
    omega
  obtain ⟨hP,hval⟩ := A.conceptual_factor_at ψ hψ hp ρ ξ hmodel ν c hc x hx ho
  refine ⟨hs',hi',hw',ha,hsw',hP,?_⟩
  intro z
  change Wε F Z ψ z = _
  rw [LocalWeil.epsilon_half, A.conceptual_factor ψ hψ hp ρ ξ hmodel ν c hc x hx ho] at heq
  have he₀ : (artinConductor F Z:ℤ) + (Module.finrank ℂ Z:ℤ) * ψ.conductor = (r:ℤ) := by
    rw [ha,hd',hψ]
    omega
  rw [LocalWeil.epsilon, he₀, heq, hval]


variable [CharZero T] [CharP (ResidueField T) 3] {V' : Type}
  [AddCommGroup V'] [Module ℂ V']
  (m' : ℕ) (hm' : ramificationIndex F T * m = m') (C : CubicParameter T m')
  [Algebra F C.E] [Algebra A.E C.E] [ValuativeExtension A.E C.E]
  [IsScalarTower F A.E C.E] [IsScalarTower F T C.E] [Module.Finite A.E C.E]
  (hK : Module.finrank A.E C.E = Module.finrank F T)
  (he : ramificationIndex A.E C.E = ramificationIndex F T)
  (hβ : C.β = algebraMap A.E C.E A.β)
  (π : Representation ℂ (Group3 T) V')
  (hC : C.Model (traceAddCharData F T ψ) π ξ.compNorm)
  (τ : FDRep ℂ (W T)) (i : restrict F T R ≅ τ)
  (hM : Matches T C.E (traceAddCharData F T ψ) m' ξ.compNorm π τ)

include hm' hK he hβ hC i hM in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
/-- Comparison over the original field from the matched norm pullback
over any prime-to-three Galois extension. -/
theorem norm_descent (ν : LocalQuasiCharData F) :
    let Y := U R (lift F ν.character)
    let r := S m (ν.conductor-1)
    smooth F Y ∧ LocalWeil.Irreducible F Y ∧ irreducibleOnWildInertia F Y ∧
      artinConductor F Y = r+3 ∧ LocalWeil.swan F Y = r ∧
      swanConductor F (P F ρ ν.character) = r ∧
      ∀ z : ℂ, Wε F Y ψ z = G F (P F ρ ν.character) ψ z := by
  have hchar : residueCharacteristic F = 3 := ringChar.eq _ 3
  have hp' : ¬ 3 ∣ m' := hm' ▸ pullback_prime T ht hp
  have hψT := TameHighCoefficient.trace_conductor F T hchar ht ψ hψ
  let μ := canonicalLocalQuasiCharData T (ContinuousQuasiChar.compNorm ν.character)
  obtain ⟨c,x,hc,hx,ho⟩ := A.exists_linearized_shift ψ hψ hp ν
  obtain ⟨hμ,hc'⟩ := TameQuadraticPullback.linearizes F T eT rfl hchar ht ψ hψ ν μ rfl c hc
  let y := Units.map (algebraMap A.E C.E).toMonoidHom x
  have hy : (y:C.E) = C.β + algebraMap T C.E (algebraMap F T c) := by
    change algebraMap A.E C.E (x:A.E) = _
    rw [hx, map_add, hβ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hS : S m' (μ.conductor-1) = eT * S m (ν.conductor-1) := by
    rw [S, S, hμ, ← hm', mul_left_comm 3 eT, Nat.mul_max_mul_left]
  have ho' : ord C.E (y:C.E) = ((-(S m' (μ.conductor-1):ℤ)):WithTop ℤ) := by
    change ord C.E (algebraMap A.E C.E (x:A.E)) = _
    rw [ord_algebraMap, he, ho, hS]
    change eT • ((-(S m (ν.conductor-1):ℤ) : ℤ) : WithTop ℤ) = _
    rw [← WithTop.coe_nsmul]
    simp
  obtain ⟨j⟩ := restrict_twist_iso F T R τ i ν.character
  obtain ⟨hsY,hiY,hwY,_,hsw,_,hval⟩ := hM.2.2.2.2.2.2.2.2.2.2 μ
  refine A.descend_twist ρ ξ ψ hψ hp hmodel R hs hi hw hd hdet T ht ν c hc x hx ho
    (U τ (lift T μ.character)) j hsY hiY hwY ?_ (hsw.trans hS) ?_
  · have hcop : (Module.finrank F A.E).Coprime nT := by
      rw [A.degree]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr ht
    rw [← (NormPullbackConstants.norm_trace_coprime F A.E T C.E hK hcop x).1]
    exact C.match_class ψT hψT hp' π ξ.compNorm hC τ hM μ _ hc' y hy ho'
  · rw [hval]
    have hgF := factor_fourth F A.E A.degree A.res A.pi A.uniformizer ψ hψ _ x ho
    have hgT := factor_fourth T C.E C.degree C.res C.pi C.uniformizer ψT hψT _ y ho'
    have hF := A.conceptual_factor ψ hψ hp ρ ξ hmodel ν c hc x hx ho
    have hT := C.conceptual_factor ψT hψT hp' π ξ.compNorm hC μ _ hc' y hy ho'
    refine NormPullbackConstants.cancel_fourth nT _ _ _ _ hgF hgT ?_
    exact NormPullbackConstants.epsilon_half F A.E T C.E hK ξ ν.character ψ x ρ π _ _
      (by intro hz; simp [hz] at hgF) hF hT

end GL3LLC.CubicParameter
