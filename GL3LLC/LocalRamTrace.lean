import GL3LLC.LocalRamType
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RepresentationTheory.Character

/-!
# Trace of the determinant-normalized order-three operator

We count roots of the characteristic polynomial with multiplicity.
The determinant condition forces the difference of the two nonreal
multiplicities to be divisible by three. The norm identity then
determines the real sign from the dimension modulo three.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalRam

open ArtinTraceCharacter IwahoriDeterminantPhase StationaryQuadraticConductor
open CubicInductionConstant EpsilonPower AutomorphicCubic CubicIwahoriBasis
open IwahoriUnits Section17IwahoriPowers GodementJacquet IwahoriTopology
open Section17Supercuspidal VectorInduction RankThree CubicStationaryArithmetic
open scoped Classical

noncomputable section

open scoped ComplexConjugate

namespace Trace

private theorem multiplicities (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (s : Multiset ℂ)
    (h : ∀ z ∈ s, z^3 = 1) :
    ∃ a b c : ℕ, s.card = a+b+c ∧ s.prod = ζ^(b+2*c) ∧
      s.sum = (a:ℂ) + b*ζ + c*ζ^2 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp⟩
  | @cons z s ih =>
    obtain ⟨a,b,c,hs,hp,ht⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    obtain ⟨i,hi,rfl⟩ := hζ.eq_pow_of_pow_eq_one (h z (Multiset.mem_cons_self _ _))
    rw [Multiset.card_cons,Multiset.prod_cons,Multiset.sum_cons,hs,hp,ht,←pow_add]
    interval_cases i
    · exact ⟨a+1,b,c,by omega,by congr 1;omega,by push_cast;ring⟩
    · exact ⟨a,b+1,c,by omega,by congr 1;omega,by push_cast;ring⟩
    · exact ⟨a,b,c+1,by omega,by congr 1;omega,by push_cast;ring⟩

private theorem norm_identity (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (a b c : ℕ) :
    4 * Complex.normSq ((a:ℂ) + b*ζ + c*ζ^2) =
      (2*(a:ℝ) - b - c)^2 + 3*((b:ℝ)-c)^2 := by
  have hz : ζ^2 = -1 - ζ := by
    have h := hζ.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one] at h
    linear_combination h
  have hc : conj ζ = ζ^2 := by
    apply mul_left_cancel₀ (hζ.ne_zero (by decide))
    rw [Complex.mul_conj',hζ.norm'_eq_one (by decide),Complex.ofReal_one,
      one_pow,←pow_succ',hζ.pow_eq_one]
  rw [hz]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  push_cast
  rw [map_add,map_add,map_mul,map_mul,Complex.conj_natCast,Complex.conj_natCast,
    Complex.conj_natCast,map_sub,map_neg,map_one,hc,hz]
  linear_combination (-4*((b:ℂ)-c)^2) * hz

private theorem units (a b c : ℕ) (hdet : 3 ∣ b + 2*c) (h : ℝ)
    (hn : 4*h = (2*(a:ℝ)-b-c)^2 + 3*((b:ℝ)-c)^2)
    (hne : 0 < h) :
    1 ≤ h ∧ (h ≤ 1 → b=c ∧ (a=c+1 ∨ c=a+1)) := by
  by_cases he : b = c
  · subst b
    have hh : h = ((a:ℝ)-c)^2 := by linear_combination hn / 4
    have hne' : a ≠ c := by
      intro hz
      rw [hz,sub_self,zero_pow (by decide)] at hh
      exact hne.ne' hh
    have lb : 1 ≤ h := by
      rw [hh]
      rcases lt_or_gt_of_ne hne' with h₁|h₁
      · have hh' : (a:ℝ)+1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt h₁
        nlinarith
      · have hh' : (c:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h₁
        nlinarith
    refine ⟨lb,fun h₁ => ⟨rfl,?_⟩⟩
    have h₂ : ((a:ℝ)-c)^2 = 1 := hh.symm.trans (le_antisymm h₁ lb)
    have h₃ : ((a:ℝ)-c-1)*((a:ℝ)-c+1) = 0 := by linear_combination h₂
    rcases mul_eq_zero.mp h₃ with ht|ht
    · left
      exact_mod_cast (show (a:ℝ)=c+1 by linarith)
    · right
      exact_mod_cast (show (c:ℝ)=a+1 by linarith)
  · have h₁ : 9 ≤ ((b:ℝ)-c)^2 := by
      rcases show b+3 ≤ c ∨ c+3 ≤ b by omega with h₁|h₁
      · have hh' : (b:ℝ)+3 ≤ c := by exact_mod_cast h₁
        nlinarith
      · have hh' : (c:ℝ)+3 ≤ b := by exact_mod_cast h₁
        nlinarith
    have h₂ : 1 < h := by nlinarith [sq_nonneg (2*(a:ℝ)-b-c)]
    exact ⟨h₂.le,fun h₃ => False.elim (h₂.not_ge h₃)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem bound (T : Module.End ℂ V) (hc : T^3 = 1) (hd : LinearMap.det T = 1)
    (hne : LinearMap.trace ℂ V T ≠ 0) :
    1 ≤ Complex.normSq (LinearMap.trace ℂ V T) ∧
    (Complex.normSq (LinearMap.trace ℂ V T) ≤ 1 →
      LinearMap.trace ℂ V T = sign (Module.finrank ℂ V)) := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have roots (z : ℂ) (hz : z ∈ T.charpoly.roots) : z^3 = 1 := by
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero).mp hz)
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    apply smul_left_injective ℂ hv.2
    change z^3 • v = (1:ℂ) • v
    rw [←hv.pow_apply,hc,Module.End.one_apply,one_smul]
  obtain ⟨a,b,c,hq,hp,ht⟩ := multiplicities ζ hζ T.charpoly.roots roots
  have hs := IsAlgClosed.splits T.charpoly
  rw [←hs.natDegree_eq_card_roots,LinearMap.charpoly_natDegree] at hq
  rw [←Module.End.det_eq_prod_roots_charpoly_of_splits hs,hd] at hp
  rw [←Module.End.trace_eq_sum_roots_charpoly_of_splits hs] at ht
  have hn := norm_identity ζ hζ a b c
  rw [←ht] at hn
  obtain ⟨lb,hunit⟩ := units a b c (hζ.dvd_of_pow_eq_one _ hp.symm) _ hn
    (Complex.normSq_pos.mpr hne)
  refine ⟨lb,fun h => ?_⟩
  obtain ⟨rfl,hm⟩ := hunit h
  have hs1 := hζ.geom_sum_eq_zero (by decide)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one] at hs1
  rw [ht, hq,sign]
  rcases hm with h|h
  · rw [if_pos (by omega),h]
    push_cast
    linear_combination (b:ℂ)*hs1
  · rw [if_neg (by omega),h]
    push_cast
    linear_combination ((a:ℂ)+1)*hs1

/-- The two operators may be treated symmetrically. No diagonalizing
basis or choice of a square root of a Gauss sum is needed. -/
theorem value (T U : Module.End ℂ V)
    (hT : T^3 = 1) (dT : LinearMap.det T = 1)
    (hU : U^3 = 1) (dU : LinearMap.det U = 1)
    (h : LinearMap.trace ℂ V T * LinearMap.trace ℂ V U = 1) :
    LinearMap.trace ℂ V T = sign (Module.finrank ℂ V) := by
  obtain ⟨_,hval⟩ := bound T hT dT (left_ne_zero_of_mul_eq_one h)
  have hu := (bound U hU dU (right_ne_zero_of_mul_eq_one h)).1
  apply hval
  calc
    _ ≤ Complex.normSq (LinearMap.trace ℂ V T) * Complex.normSq (LinearMap.trace ℂ V U) :=
      le_mul_of_one_le_right (Complex.normSq_nonneg _) hu
    _ = 1 := by rw [←Complex.normSq_mul,h,Complex.normSq_one]

end Trace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  {hdeg : Module.finrank F E = 3} {hres : residueDegree F E = 1}
  {pi : ringOfIntegers E} {hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)}
  {ψ : LocalAddCharData F} {m : ℕ} {β : E} {ξ : ContinuousQuasiChar E}

namespace Model

variable (D : Model (F:=F) (E:=E) hdeg hres pi hpi ψ m β ξ)

def normalized (z : Eˣ) : Module.End ℂ D.V := (ξ z:ℂ)⁻¹ • D.Λ (D.torus z)

theorem normalized_cube (z : Eˣ) : D.normalized z ^ 3 = 1 := by
  have hz : (3:ℤ) ∣ unitOrder E (z^3) := by
    have h : unitOrder E (z^3) = 3*unitOrder E z := by
      apply WithTop.coe_injective
      rw [←ord_coe_eq_unitOrder,Units.val_pow_eq_pow_val,ord_pow,ord_coe_eq_unitOrder]
      rw [←WithTop.coe_nsmul]
      simp
    exact ⟨_,h⟩
  rw [normalized,smul_pow,←map_pow D.Λ,←map_pow D.torus]
  have hs : D.Λ (D.torus (z^3)) = (ξ (z^3) : ℂ) • (1 : Module.End ℂ D.V) :=
    D.scalar _ (Or.inr hz)
  rw [hs,map_pow ξ,Units.val_pow_eq_pow_val,inv_pow,inv_smul_smul₀ (pow_ne_zero _ (Units.ne_zero _))]

/-- On the torus modulo Fˣ U_E¹ the normalized determinant has exponent
dividing three. The p-power normalization therefore forces it to be one. -/
theorem determinant (ht : ¬ residueCharacteristic F ∣ 3) (z : Eˣ) :
    LinearMap.det (D.normalized z) = 1 := by
  obtain ⟨r,hr⟩ := D.primary z
  change LinearMap.det (D.normalized z) ^ (residueCharacteristic F ^ r) = 1 at hr
  have h₃ : LinearMap.det (D.normalized z) ^ 3 = 1 := by
    rw [←map_pow,D.normalized_cube,map_one]
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr) (orderOf_dvd_of_pow_eq_one h₃)
  have hc := ((residueCharacteristic_prime F).coprime_iff_not_dvd.mpr ht).pow_left r
  rw [hc.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

theorem trace_of_ad (ht : ¬ residueCharacteristic F ∣ 3) (hm : Even m) (z : Eˣ)
    (had : (Representation.linHom D.Λ D.Λ).character (D.torus z) = 1) :
    LinearMap.trace ℂ D.V (D.Λ (D.torus z)⁻¹) = (ξ z:ℂ)⁻¹ * sign (residueCard F) := by
  rw [Representation.char_linHom,Representation.character,Representation.character] at had
  have hh : LinearMap.trace ℂ D.V (D.normalized z⁻¹) *
      LinearMap.trace ℂ D.V (D.normalized z) = 1 := by
    rw [normalized,normalized,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      map_inv ξ,Units.val_inv_eq_inv_val,inv_inv,map_inv D.torus,
      mul_mul_mul_comm,had,mul_inv_cancel₀ (Units.ne_zero _),one_mul]
  have hv := Trace.value _ _ (D.normalized_cube z⁻¹) (D.determinant ht z⁻¹)
    (D.normalized_cube z) (D.determinant ht z) hh
  rw [normalized,map_smul,smul_eq_mul,map_inv ξ,Units.val_inv_eq_inv_val,inv_inv,
    map_inv D.torus,D.dimension hm] at hv
  rw [←hv,inv_mul_cancel_left₀ (Units.ne_zero _)]

end Model

end

end GL3LLC.LocalRam
