import GL3LLC.FourierAutomorphicValue
import GL3LLC.FourierTamePower
import GL3LLC.FourierTwistCoefficient
import GL3LLC.FourierGaussian
import GL3LLC.BoundaryCompositumNorm

/-!
# Tame transfer of the automorphic matrix factor

In a commuting square of Laurent substitutions, the two norms and
traces agree by transitivity. For the power substitution the linearizer
is unchanged after pullback. In odd degree the leading coefficient in
the low-twist Gaussian changes by a square when that sum occurs.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open LaurentEmbedding WittPolar HahnSeries CubicQuadraticGauss CubicResidueData
open ResidualCharThree GodementJacquet CompactInducedLine

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

namespace MatrixTransfer

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (a : ℕ) (ha : 0 < a)
  (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = a)
  (V : k⸨X⸩) (hV : 0 < V.order) (hv : V.order = 3)

local notation "P" => TamePower.param k a
local notation "hP" => TamePower.positive k a ha

variable (hsq : ∀ x, embed U hU (embed T hT x) = embed V hV (embed (TamePower.param k a) (TamePower.positive k a ha) x))

omit [Finite k] [CharP k 3] in
include hsq in
theorem norm_trace_square (x : k⸨X⸩) :
    Algebra.norm k⸨X⸩ (Extension.identify T hT
      (Algebra.norm k⸨X⸩ (Extension.identify U hU x))) =
      Algebra.norm k⸨X⸩ (Extension.identify P hP
        (Algebra.norm k⸨X⸩ (Extension.identify V hV x))) ∧
    Algebra.trace k⸨X⸩ (Extension T hT) (Extension.identify T hT
      (Algebra.trace k⸨X⸩ (Extension U hU) (Extension.identify U hU x))) =
      Algebra.trace k⸨X⸩ (Extension P hP) (Extension.identify P hP
        (Algebra.trace k⸨X⸩ (Extension V hV) (Extension.identify V hV x))) := by
  let E := Extension T hT
  let L := Extension P hP
  let M := Extension U hU
  letI : Algebra E M := Extension.algebra U hU
  letI : Algebra L M := Extension.algebra V hV
  letI : Module.Finite E M := Extension.finite U hU
  letI : Module.Finite L M := Extension.finite V hV
  letI : Algebra k⸨X⸩ M := ((algebraMap E M).comp (algebraMap k⸨X⸩ E)).toAlgebra
  letI : IsScalarTower k⸨X⸩ E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k⸨X⸩ L M := IsScalarTower.of_algebraMap_eq hsq
  have h := BoundaryCompositum.norm_commute k⸨X⸩ E L M (Extension.identify U hU x)
  have h' :=
    BoundaryCompositum.trace_commute k⸨X⸩ E L M (Extension.identify U hU x)
  exact ⟨h,h'⟩

omit [CharP k 3] in
include hsq hu in
theorem norm_mul (ξ ν : ContinuousQuasiChar k⸨X⸩) (X : k⸨X⸩ˣ) :
    (normLine U hU ξ * normLine V hV (TamePower.pull k a ha ν))
      (Units.map (embed U hU).toMonoidHom X) = ((ξ * normLine T hT ν) X) ^ a := by
  let Y := Units.map (embed U hU).toMonoidHom X
  have hy : normUnits k⸨X⸩ (Extension U hU) Y = X ^ a := by
    apply Units.ext
    rw [coe_normUnits,norm_apply,Units.val_pow_eq_pow_val]
    change Algebra.norm k⸨X⸩ (algebraMap k⸨X⸩ (Extension U hU) (X : k⸨X⸩)) = _
    rw [Algebra.norm_algebraMap,Extension.degree,hu,Int.toNat_natCast]
  have he : normUnits k⸨X⸩ (Extension P hP) (normUnits k⸨X⸩ (Extension V hV) Y) =
      normUnits k⸨X⸩ (Extension T hT) (normUnits k⸨X⸩ (Extension U hU) Y) := by
    apply Units.ext
    simpa only [coe_normUnits,norm_apply] using!
      (norm_trace_square T hT a ha U hU V hV hsq (Y : k⸨X⸩)).1.symm
  rw [ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.mul_apply,normLine_apply,
    normLine_apply,normLine_apply,TamePower.pull_apply,he,hy]
  change ξ (X ^ a) * normLine T hT ν (X ^ a) = (ξ X * normLine T hT ν X) ^ a
  rw [map_pow,map_pow,mul_pow]

include h3 hsq hv hu in
theorem phase (X : k⸨X⸩) (hmod : a ≡ 1 [MOD 3]) :
    absoluteTraceAddCharThreeUnits k standardPsi0 (phaseResidue V (embed U hU X)) =
      absoluteTraceAddCharThreeUnits k standardPsi0 (phaseResidue T X) ^ a := by
  have h1 (S : k⸨X⸩) (hS : 0 < S.order) (hs : S.order = 3) (x : k⸨X⸩) :
      absoluteTraceAddCharThreeUnits k standardPsi0 (phaseResidue S x) =
        (laurentPsi k).character
          (Algebra.trace k⸨X⸩ (Extension S hS) (Extension.identify S hS x)) := by
    simpa using (shifted_residue S hS hs x 0 x (by simp)).symm
  rw [h1 V hV hv,h1 T hT h3]
  let z := Algebra.trace k⸨X⸩ (Extension V hV) (Extension.identify V hV (embed U hU X))
  have ht : (laurentPsi k).character z = (laurentPsi k).character
      (Algebra.trace k⸨X⸩ (Extension P hP) (Extension.identify P hP z)) := by
    rw [laurentPsi_units,laurentPsi_units,TamePower.trace_coeff_zero k a ha,
      show (a : k) = 1 by simpa using (CharP.natCast_eq_natCast k 3).mpr hmod,one_mul]
  have hs := (norm_trace_square T hT a ha U hU V hV hsq (embed U hU X)).2
  rw [← Extension.algebraMap_apply,Algebra.trace_algebraMap,Extension.degree,hu,
    Int.toNat_natCast,map_nsmul,map_nsmul] at hs
  rw [ht,← hs]
  exact AddChar.map_nsmul_eq_pow (laurentPsi k).character.toAddChar _ _

omit [Finite k] [CharP k 3] in
/-- Scaling the quadratic coefficient by a nonzero square is a change
of variable in the actual finite sum. -/
theorem G_square [Fintype k] (Ψ : FiniteAddChar k) (b z : k) (hz : z ≠ 0) :
    G k Ψ (z^2 * b) = G k Ψ b := by
  rw [G,G,← Equiv.sum_comp (Equiv.mulLeft₀ z hz) (fun x => Ψ (b * x^2))]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change Ψ (z^2*b*x^2) = Ψ (b*(z*x)^2)
  rw [mul_pow,← mul_assoc,mul_comm b]

omit [CharP k 3] in
theorem order_of_ord {x : k⸨X⸩} {m : ℕ} (hx : ord k⸨X⸩ x = ↑(-(m : ℤ))) :
    x.order = -(m : ℤ) := by
  have hx0 := (ord_ne_top_iff _).mp (by rw [hx]; exact WithTop.coe_ne_top)
  rwa [ord_laurent hx0,WithTop.coe_eq_coe] at hx

omit [CharP k 3] in
include hu in
theorem ord_embed (m : ℕ) (x : k⸨X⸩) (hx : ord k⸨X⸩ x = ↑(-(m : ℤ))) :
    ord k⸨X⸩ (embed U hU x) = ↑(-((a*m : ℕ) : ℤ)) := by
  have hx0 := (ord_ne_top_iff _).mp (by rw [hx]; exact WithTop.coe_ne_top)
  rw [ord_laurent ((map_ne_zero_iff (embed U hU) (embed U hU).injective).mpr hx0),
    embed_order,hu,order_of_ord hx,Nat.cast_mul,mul_neg]

theorem gauss_fourth (m d : ℕ) (hp : ¬ 3 ∣ m) (B c : k⸨X⸩)
    (hB : ord k⸨X⸩ B = ↑(-(m : ℤ)))
    (hc : 0 < d → ord k⸨X⸩ c = ↑(-(d : ℤ))) :
    residualGauss m d (B.coeff (-(m:ℤ))) (c.coeff (-(d:ℤ))) ^ 4 = 1 := by
  letI := Fintype.ofFinite k
  have hn {x : k⸨X⸩} {r : ℕ} (hx : ord k⸨X⸩ x = ↑(-(r : ℤ))) :
      x.coeff (-(r : ℤ)) ≠ 0 := by
    rw [← order_of_ord hx,Ne,coeff_order_eq_zero]
    exact (ord_ne_top_iff _).mp (by rw [hx]; exact WithTop.coe_ne_top)
  have hsel : (if 3*d < m then B.coeff (-(m:ℤ)) else c.coeff (-(d:ℤ))) ≠ 0 := by
    split
    · exact hn hB
    exact hn (hc (by omega))
  unfold residualGauss
  split
  · rw [show 4 = 2*2 from rfl,pow_mul,G_sq k (by rw [ringChar.eq k 3]; decide) _
      (gaussian_psi_ne_one k) _ hsel,finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero)]
  rw [one_pow]

include hu in
/-- The low branch uses the square of a uniformizer scaling when m
is even. The high branch uses the identical coefficient of the twist. -/
theorem gauss_odd (ho : Odd a) (m d : ℕ) (B c : k⸨X⸩)
    (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) :
    residualGauss (a*m) (a*d)
      ((embed U hU B).coeff (-((a*m : ℕ):ℤ)))
      ((embed P hP c).coeff (-((a*d : ℕ):ℤ))) =
    residualGauss m d (B.coeff (-(m:ℤ))) (c.coeff (-(d:ℤ))) := by
  letI := Fintype.ofFinite k
  have he : Even (max (a*m) (3*(a*d))) ↔ Even (max m (3*d)) := by
    rw [mul_left_comm 3 a, Nat.mul_max_mul_left, Nat.even_mul, or_iff_right
      (Nat.not_even_iff_odd.mpr ho)]
  have hl : 3 * (a*d) < a*m ↔ 3*d < m := by
    rw [mul_left_comm 3 a,mul_lt_mul_iff_right₀ ha]
  rw [residualGauss,residualGauss,if_congr he rfl rfl,if_congr hl rfl rfl,
    TamePower.embed_coeff_neg k a ha]
  split
  · rename_i hr
    split
    · rename_i hlt
      rw [max_eq_left hlt.le] at hr
      have hbe : (embed U hU B).order = -((a*m : ℕ) : ℤ) := by
        rw [embed_order,hu,order_of_ord hB,Nat.cast_mul,mul_neg]
      rw [← hbe,← leadingCoeff_eq, embed_leading,← order_of_ord hB,← leadingCoeff_eq]
      obtain ⟨s,hs⟩ := hr
      have hsq : U.leadingCoeff ^ B.order = (U.leadingCoeff ^ (-(s:ℤ)))^2 := by
        rw [order_of_ord hB,hs,Nat.cast_add,neg_add,zpow_add₀
          (leadingCoeff_ne_zero.mpr (parameter_ne_zero U hU)),sq]
      rw [hsq]
      exact G_square _ _ _ (zpow_ne_zero _ (leadingCoeff_ne_zero.mpr (parameter_ne_zero U hU)))
    rfl
  rfl

end MatrixTransfer

open MatrixTransfer

/-- Tame transfer for the actual compact inductions on a commuting square.
The fourth power comparison applies in degree four. In degree thirteen
the comparison is exact. -/
theorem matrix_transfer
    (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
    (a : ℕ) (ha : 0 < a) (hmod : a ≡ 1 [MOD 3])
    (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = a)
    (V : k⸨X⸩) (hV : 0 < V.order) (hv : V.order = 3)
    (hsq : ∀ x, embed U hU (embed T hT x) =
      embed V hV (embed (TamePower.param k a) (TamePower.positive k a ha) x))
    (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m) (B : k⸨X⸩)
    (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (ξ : ContinuousQuasiChar k⸨X⸩)
    (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
    (ht : Extension.CubicAdapted T hT h3 m B ξ I χ)
    (J : Subgroup (Group3 k⸨X⸩)) (η : J →* ℂˣ)
    (ht' : Extension.CubicAdapted V hV hv (a*m) (embed U hU B) (normLine U hU ξ) J η)
    (ν : ContinuousQuasiChar k⸨X⸩) :
    let Δ : ℂ := central k⸨X⸩ (twist k⸨X⸩ (rep I χ) ν) (laurentPsi k)
    let Δ' : ℂ := central k⸨X⸩ (twist k⸨X⸩ (rep J η) (TamePower.pull k a ha ν)) (laurentPsi k)
    (Δ' / Δ ^ a)^4 = 1 ∧ (a ≡ 1 [MOD 4] → Δ' = Δ ^ a) := by
  let P := TamePower.param k a
  let hP := TamePower.positive k a ha
  let ν' := TamePower.pull k a ha ν
  have hp' : ¬ 3 ∣ a*m :=
    Nat.prime_three.not_dvd_mul (by unfold Nat.ModEq at hmod; omega) hp
  have hB' := ord_embed a U hU hu m B hB
  obtain ⟨w,⟨hw,_,hr⟩,_⟩ := standard_representative ν
  let c := twistCoefficient ν w
  have hc : CubicWeil.Linearizes _ (laurentPsi k) (canonicalLocalQuasiCharData _ ν) c :=
    linearizes_of_standard ν w hw hr
  obtain ⟨hd,hc'⟩ := TamePower.linearizes k a ha hmod ν c hc
  obtain ⟨X,hX,_⟩ := shifted_unit T hT h3 m hp B hB ν c hc
  let Y := Units.map (embed U hU).toMonoidHom X
  have hy : (Y : k⸨X⸩) = embed U hU B + embed V hV (embed P hP c) := by
    change embed U hU (X : k⸨X⸩) = _
    rw [hX,map_add,hsq]
  have v := (automorphic_value T hT h3 m hm hp B hB ξ I χ ht ν c hc X hX).2
  have v' := (automorphic_value V hV hv (a*m) (Nat.mul_pos ha hm) hp'
    _ hB' _ J η ht' ν' _ hc' Y hy).2
  have hg := gauss_fourth m (sw ν) hp B c hB
    (fun h => (hc.1.resolve_left (fun z => h.ne' z.1)).2)
  have hg' := gauss_fourth (a*m) (sw ν') hp' (embed U hU B) (embed P hP c) hB'
    (fun h => (hc'.1.resolve_left (fun z => h.ne' z.1)).2)
  have hnorm := norm_mul T hT a ha U hU hu V hV hsq ξ ν X
  have hphase := phase T hT h3 a ha U hU hu V hV hv hsq (X : k⸨X⸩) hmod
  change absoluteTraceAddCharThreeUnits k standardPsi0 (phaseResidue V (Y : k⸨X⸩)) = _ at hphase
  rw [hnorm,hphase,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,← inv_pow,← mul_pow] at v'
  intro Δ Δ'
  have hne : Δ ≠ 0 := Units.ne_zero _
  constructor
  · rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hne)),one_mul]
    unfold Δ Δ'
    rw [v',v,mul_pow,hg',mul_one,pow_right_comm _ a 4]
    conv_rhs => rw [pow_right_comm _ a 4,mul_pow,hg,mul_one]
  intro h4
  have ho : Odd a := by
    unfold Nat.ModEq at h4
    exact ⟨a/2, by omega⟩
  have hga := gauss_odd a ha U hU hu ho m (sw ν) B c hB
  unfold Δ Δ'
  rw [v',v,hd,hga]
  conv_rhs => rw [mul_pow]
  congr 1
  have he : a = 4 * (a/4) + 1 := by unfold Nat.ModEq at h4; omega
  exact (show _ ^ a = _ from by rw [he,pow_succ,pow_mul,hg,one_pow,one_mul]).symm

end
end GL3LLC.Fourier
