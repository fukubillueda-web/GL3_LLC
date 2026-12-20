import GL3LLC.BoundaryNormPullback
import GL3LLC.BoundaryCyclicMatch
import GL3LLC.AutomorphicSelfTwistBound
import GL3LLC.ClassicalLocalConverse
import GL3LLC.BoundaryTwistDigits

/-!
# The nine self-twists after base change

The primed equations give a cyclic inducing field and the Weil
self-twists. Local converse, followed by the source bound, identifies
their characters with the automorphic self-twists. Their digits exhaust
the original octic plane because the scaling unit squares to one in
the residue field.
-/

open LanglandsFirstMainLemma Polynomial
namespace GL3LLC

open CubicResidueData CubicTwistResidue CubicComparison LocalWeil
open AutomorphicLeadingRoot GodementJacquet ResidualCharThree
open BoundaryResidueRootPlane BoundaryOcticPlane BoundaryPrimedQuartic
open BoundaryTameSplittingCompletion2

namespace BoundaryTwistDigits

variable (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [CharP (ResidueField T) 3]

def Realizes (b : ℕ) (φ : LocalAddCharData T) (ϖ : ringOfIntegers T)
    (X : Subgroup (ContinuousQuasiChar T)) (S B : ResidueField T) : Prop :=
  ∃ e : X ≃* Multiplicative (boundaryRootModule S B), ∀ η : X,
    ∃ (c : T) (r : ringOfIntegers T), (r:T) = c * (ϖ:T)^b ∧
      (∀ z ∈ unitFiltration T (b/2+1), η.val z = φ.character (c * ((z:T)-1))) ∧
      residueMap T r = (e η).toAdd.val

end BoundaryTwistDigits

namespace CubicParameter

variable {T V : Type} [Field T] [CharZero T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [CharP (ResidueField T) 3]
  [AddCommGroup V] [Module ℂ V] {b : ℕ}
  (B : CubicParameter T (4*b)) (hp : ¬ 3 ∣ 4*b)
  (e : ℤ) (he : ord T (3:T) = (e:WithTop ℤ)) (hlt : 2*(b:ℤ) < 3*e)
  (N s : T) (hA : B.Depressed N s)
  (hs : s = 0 ∨ ord T s = ((-((2*b:ℕ):ℤ):ℤ):WithTop ℤ))
  (hN : ord T N = ((-((4*b:ℕ):ℤ):ℤ):WithTop ℤ))
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1) (hφ₀ : NormalizedPsi T φ)
  (had : B.IsAdapted φ) (ρ : Representation ℂ (Group3 T) V)
  (ξ : ContinuousQuasiChar B.E) (hmodel : B.Model φ ρ ξ)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (τ : FDRep ℂ (W T)) (hM : Matches T B.E φ (4*b) ξ ρ τ)
  (hn : Nat.card (SelfTwist.X τ) = 9)

include hp he hlt hA hs hφ hφ₀ had hmodel hM hn in
set_option maxHeartbeats 1000000 in
theorem matched_twist_digits (S₀ B₀ : ResidueField T)
    (hS : ∀ v : ringOfIntegers T, (v:T) = s * (ϖ:T)^(2*b) → residueMap T v = S₀)
    (hB : residueMap T (leadingUnit T ϖ hϖ (4*b) N hN) ^ 2 = B₀ ^ 2) :
    selfTwists T τ = AutomorphicSelfTwist.X T ρ ∧
      Nat.card (AutomorphicSelfTwist.X T ρ) = 9 ∧
      BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ) S₀ B₀ := by
  have hb : ¬3 ∣ b := fun h => hp (dvd_mul_of_dvd_right h 4)
  have hred : ∀ x : ringOfIntegers T, φ.character (x:T) =
      absoluteTraceAddCharThreeUnits (ResidueField T) standardPsi0 (1 * residueMap T x) := by
    intro x
    rw [one_mul]
    exact Units.ext (hφ₀ x)
  obtain ⟨hx,_,hf,hbnd⟩ := B.source_self_twist_bound b hb rfl e he hlt N s hA hs
    φ hφ 1 (one_pow _) hred had ρ ξ hmodel ϖ hϖ
  obtain ⟨heq,hc⟩ := selfTwists_eq T φ hφ (4*b) ξ ρ τ hM hn hf hbnd
  refine ⟨heq,hc,?_⟩
  rw [heq]
  apply BoundaryTwistDigits.exists_digit_equiv T b (by omega) φ hφ ϖ hϖ _ S₀ B₀ _ hc
  intro η hη hne
  let ν := canonicalLocalQuasiCharData T η
  obtain ⟨hd,c,ho,hl,hr⟩ := hx ν hne hη
  refine ⟨hd,c,ho,?_,?_⟩
  · have hl' := hl.2
    rw [ν.isConductor.unique hd, Nat.add_sub_cancel] at hl'
    exact hl'
  · dsimp only at hr ⊢
    rw [hS (scaledSecond T b ϖ hϖ s (second_bound b s hs)) rfl, hB] at hr
    exact hr

end CubicParameter
namespace BoundaryTameBase

variable (F T : Type) [Field F] [Field T] [CharZero T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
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

local notation "H₀" => scale_order F T m b hb ϖ hϖ
local notation "S₀" => scaledS F T m N s hN hs ((ϖ:T)^b) H₀
local notation "B₀" => scaledB F T m N s hN hs ((ϖ:T)^b) H₀
local notation "eT" => ramificationIndex F T

omit [CharZero T] [Module.Finite F T] [CharP (ResidueField F) 3]
  [CharP (ResidueField T) 3] in
include hb he hlt in
theorem upper_bound :
    ord T (3:T) = (((eT:ℤ)*e:ℤ):WithTop ℤ) ∧ 2*(b:ℤ) < 3*((eT:ℤ)*e) := by
  constructor
  · rw [← map_ofNat (algebraMap F T) 3, ord_algebraMap, he,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
  · have hl := mul_lt_mul_of_pos_left hlt (show (0:ℤ) < eT by exact_mod_cast (ramificationIndex_pos F T))
    have heq : (eT:ℤ) * m = 4 * b := by exact_mod_cast hb
    linarith

include ht hp hε he hlt hφ hφ₀ had hmodel hA in
set_option maxHeartbeats 2200000 in
theorem cyclic_twists :
    ∃ (D : CubicParameter T (4*b)) (χ : ContinuousQuasiChar D.E) (hgal : IsGalois T D.E),
      letI : Algebra.IsSeparable T D.E := hgal.1
      let τ := induced T D.E χ
      D.HasDifferent (2*b) ∧ IsMultiplicativeConductor D.E χ (2*b+1) ∧
      (∀ g : D.E ≃ₐ[T] D.E, g ≠ 1 →
        ord D.E (g (D.pi : D.E) / (D.pi : D.E) - 1) = ((b:ℤ):WithTop ℤ)) ∧
      Matches T B.E φ (4*b) ξ ρ τ ∧ Nat.card (SelfTwist.X τ) = 9 ∧
      selfTwists T τ = AutomorphicSelfTwist.X T ρ ∧
      Nat.card (AutomorphicSelfTwist.X T ρ) = 9 ∧
      BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ) S₀ B₀ := by
  have hp' : ¬ 3 ∣ 4*b := hb ▸ CubicParameter.pullback_prime T ht hp
  obtain ⟨he',hlt'⟩ := upper_bound F T m b hb e he hlt
  have hN' := N_order F T m N hN b hb u hε
  have hs' := s_order F T m s hs b hb u hε
  obtain ⟨v,y,hv,hy,hy0,hsq,hspl⟩ :=
    exists_primed_root F T m N s hN hs b hb ϖ hϖ u hε hN'
  obtain ⟨D,χ,hgal,hd,hχ,hM,hn,hbr⟩ :=
    B.cyclic_match φ hφ hφ₀ (2*b) b rfl (by omega) hp' _ he' (by simpa using hlt')
      _ _ hA hs' hN' ϖ hϖ v hv y hy hy0 hsq hspl had ρ ξ hmodel
  exact ⟨D,χ,hgal,hd,hχ,hbr,hM,hn,
    B.matched_twist_digits hp' _ he' hlt' _ _ hA hs' hN' φ hφ hφ₀ had
      ρ ξ hmodel ϖ hϖ _ hM hn S₀ B₀
      (leading_s F T m N s hN hs b hb ϖ hϖ u hε)
      (leading_B_sq F T m N s hN hs b hb ϖ hϖ u hε hN')⟩

end BoundaryTameBase
end GL3LLC
