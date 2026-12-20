import GL3LLC.FourierSmallPolar
import GL3LLC.FourierTameSquare
import GL3LLC.FourierQuarticBranch

/-!
# The two polar inputs on the common source curve

Use the leading coefficient and a possible simple pole. For m = 1
the extra coefficient is zero. The critical function has denominator
of order m and the ratio b/β is a rational function of degree three
at zero. The same identities hold after the upper source substitution.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section


structure Profile (k : Type) [Field k] (m : ℕ) where
  A : kˣ
  d : k
  shape : (m = 1 ∧ d = 0) ∨ m = 2

variable {k : Type} [Field k] {m n : ℕ}

namespace Profile

variable (P : Profile k m)

def leading := single (-(m:ℤ)) (P.A : k)
def lower : k⸨X⸩ := single (-1) P.d
def wild : k⸨X⸩ := P.leading + P.lower
def beta : k⸨X⸩ := -P.leading + P.lower
def time (c : kˣ) := criticalB m c / P.beta

include P in
theorem positive : 0 < m := by
  have := P.shape
  omega

include P in
theorem small : m < 3 := by
  have := P.shape
  omega

variable [Finite k] [CharP k 3]

theorem of_parameter (w : WittPolar.Vector k n) (h : Standard w) (hw : weight w = m)
    (hm : m = 1 ∨ m = 2) (Γ : ContinuousQuasiChar k⸨X⸩) (hr : Represents w Γ) :
    ∃ (P : Profile k m) (τ : ContinuousQuasiChar k⸨X⸩),
      w = last n P.wild ∧ critical w m = P.beta ∧
      QuasiCharTrivialOnUnitFiltration _ τ 1 ∧ Γ = τ * asChar k P.wild := by
  have hex : ∃ P : Profile k m, w = last n P.wild ∧ critical w m = P.beta := by
    rcases hm with rfl | rfl
    · obtain ⟨g,he,hc⟩ := small_polar_one w h hw
      refine ⟨⟨g,0,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
      simpa only [wild,beta,leading,lower,Nat.cast_one,map_zero,add_zero] using And.intro he hc
    obtain ⟨g,d,he,hc⟩ := small_polar_two w h hw
    exact ⟨⟨g,d,Or.inr rfl⟩,he,hc⟩
  obtain ⟨P,he,hc⟩ := hex
  refine ⟨P,Γ * (character w)⁻¹,he,hc,hr,?_⟩
  rw [he,character_last,inv_mul_cancel_right]

omit [CharP k 3] in
theorem leading_ord : ord k⸨X⸩ P.leading = ↑(-(m:ℤ)) := by
  rw [leading,ord_laurent (single_ne_zero P.A.ne_zero),order_single P.A.ne_zero]

omit [CharP k 3] in
theorem lower_ord : (↑(-(m:ℤ)) : WithTop ℤ) ≤ (2:ℕ) • ord k⸨X⸩ P.lower := by
  by_cases hd : P.d = 0
  · simp [lower,hd,two_smul]
  have hm := P.shape.resolve_left (fun h => hd h.2)
  rw [lower,ord_laurent (single_ne_zero hd),order_single hd,← WithTop.coe_nsmul,
    WithTop.coe_le_coe,nsmul_eq_mul,hm]
  decide

omit [CharP k 3] in
theorem beta_ord : ord k⸨X⸩ P.beta = ↑(-(m:ℤ)) :=
  (coefficients_two m P.positive P.leading P.lower P.leading_ord P.lower_ord).1

omit [CharP k 3] in
theorem beta_ne : P.beta ≠ 0 :=
  (ord_ne_top_iff _).mp (by rw [P.beta_ord]; simp)

omit [CharP k 3] in
theorem time_ord (c : kˣ) : ord k⸨X⸩ (P.time c) = 3 := by
  rw [time,ord_div,ord_criticalB,P.beta_ord,← WithTop.LinearOrderedAddCommGroup.coe_sub]
  simp

variable (U : k⸨X⸩) (hU : 0 < U.order)

omit [Finite k] [CharP k 3] in
theorem leading_subst : embed U hU P.leading = C (P.A : k) / U ^ m := by
  rw [leading,embed_single,zpow_neg,zpow_natCast,div_eq_mul_inv]

omit [Finite k] [CharP k 3] in
theorem lower_subst : embed U hU P.lower = C P.d / U := by
  rw [lower,embed_single,zpow_neg,zpow_one,div_eq_mul_inv]

omit [Finite k] [CharP k 3] in
theorem beta_subst : embed U hU P.beta = (-C (P.A : k) + C P.d * U) / U ^ m := by
  rw [beta,map_add,map_neg,leading_subst,lower_subst]
  have hu := parameter_ne_zero U hU
  rcases P.shape with ⟨hm,hd⟩ | hm
  · rw [hd,map_zero,zero_mul,add_zero,zero_div,add_zero,neg_div]
  subst m
  field_simp

omit [Finite k] [CharP k 3] in
theorem time_subst (c : kˣ) :
    embed U hU (P.time c) = C (c : k) * U ^ 3 / (-C (P.A : k) + C P.d * U) := by
  rw [time,map_div₀,criticalB,embed_single,beta_subst,div_div_eq_mul_div, mul_assoc]
  have ht := parameter_ne_zero U hU
  rw [← zpow_natCast U m,← zpow_add₀ ht,sub_add_cancel]
  rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]

omit [CharP k 3] in
theorem subst_bounds (a : ℕ) (hu : U.order = (a : ℤ)) :
    ord k⸨X⸩ (embed U hU P.leading) = ↑(-((a*m:ℕ):ℤ)) ∧
    (↑(-((a*m:ℕ):ℤ)) : WithTop ℤ) ≤ (2:ℕ) • ord k⸨X⸩ (embed U hU P.lower) := by
  refine ⟨beta_order a U hU hu m _ P.leading_ord,?_⟩
  by_cases hd : P.d = 0
  · simp [lower,hd,two_smul]
  have hm := P.shape.resolve_left (fun h => hd h.2)
  have h₁ : ord k⸨X⸩ P.lower = ↑(-((1:ℕ):ℤ)) := by
    rw [lower,ord_laurent (single_ne_zero hd),order_single hd,Nat.cast_one]
  rw [beta_order a U hU hu 1 _ h₁,← WithTop.coe_nsmul,WithTop.coe_le_coe,nsmul_eq_mul,
    hm,mul_one]
  simp
  omega

end Profile

end
end GL3LLC.Fourier.Quartic
