import GL3LLC.AffineLangNorm
import GL3LLC.FourierRegularShift

/-!
# Evaluation of a Laurent character on a family of units

On the principal jet of the family, the ratio of two lifts to the Lang
cover is fixed by coefficient Frobenius, hence defined over the constant
field. Translation by these jets commutes with étale transport. The
resulting character of the fundamental group evaluates at geometric
Frobenius by the norm, with a separate constant factor accounting for
the parameter power and leading coefficient.
-/

open LanglandsFirstMainLemma
open scoped PowerSeries LaurentSeries Polynomial GL3LLC.CloseFields

namespace GL3LLC

open PowerSeries LaurentConstants Fourier WittPolar AffineEtale
noncomputable section

namespace AffineEtale.Lang

variable {k : Type} [Field k] [Finite k] [CharP k 3] {R : Type} [CommRing R]

private theorem coeff_mul_one {a : R⟦X⟧} (ha : coeff 0 a = 1) (b : R⟦X⟧) (j : ℕ) :
    coeff j (a * b) = coeff j b +
      ∑ t ∈ Finset.range j, coeff (j-t) a * coeff t b := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i t => coeff i b * coeff t a),Finset.sum_range_succ,Nat.sub_self,ha,mul_one,add_comm]
  exact congrArg (coeff j b + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem sol_iff (k : Type) [Field k] [Finite k] [CharP k 3] [CharP R 3]
    {n : ℕ} {a b : R⟦X⟧} (ha : coeff 0 a = 1) :
    Sol (Nat.card k) n (fun j => coeff j a) (fun j => coeff j b) ↔
      coeff 0 b = 1 ∧ Agree n (PowerSeries.map (qPow k R 1) b) (a * b) := by
  simp only [Sol,Agree,coeff_map,qPow_apply,pow_one,coeff_mul_one ha]

/-- A chosen cover for a polynomial family of principal units. -/
structure Data (k : Type) [Field k] [Finite k] where
  n : ℕ
  a : k[X]⟦X⟧
  ha : coeff 0 a = 1
  T : Torsor (Nat.card k) n (fun j => coeff j a)

namespace Data

variable (D : Data k)
variable {x y : Point k[X]}

/-- The series of coefficients at a lift to the finite étale cover. -/
def series [Algebra k[X] R] (b : D.T.A.S →ₐ[k[X]] R) : R⟦X⟧ :=
  PowerSeries.mk (fun j => b (D.T.b j))

omit [CharP k 3] in
@[simp] theorem coeff_series [Algebra k[X] R] (b : D.T.A.S →ₐ[k[X]] R) (j : ℕ) :
    coeff j (D.series b) = b (D.T.b j) := coeff_mk _ _

omit [CharP k 3] in
theorem series_one [Algebra k[X] R] (b : D.T.A.S →ₐ[k[X]] R) :
    coeff 0 (D.series b) = 1 := by rw [D.coeff_series,D.T.sol.1,map_one]

theorem lang [Algebra k[X] R] [CharP R 3] (b : D.T.A.S →ₐ[k[X]] R) :
    Agree D.n (PowerSeries.map (qPow k R 1) (D.series b))
      (PowerSeries.map (algebraMap k[X] R) D.a * D.series b) := by
  have ha : coeff 0 (PowerSeries.map (algebraMap k[X] R) D.a) = 1 := by
    rw [coeff_map,D.ha,map_one]
  apply ((sol_iff k ha).mp _).2
  simpa only [coeff_map,coeff_series,Function.comp_def,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,AlgHom.commutes] using D.T.sol.map b.toRingHom

/-- The two lifts differ by a jet over k, because their quotient is
fixed by the q-power map coefficient by coefficient. -/
theorem ratio (b c : Fiber x D.T.A) :
    ∃ d : k⟦X⟧, coeff 0 d = 1 ∧ Agree D.n (D.series b)
      (PowerSeries.map (x.map.comp Polynomial.C) d * D.series c) := by
  letI : CharP x.Ω 3 := CharP.of_ringHom_of_ne_zero x.map 3 (by decide)
  let r := D.series b * (D.series c)⁻¹
  let f := x.map.comp Polynomial.C
  have he : r * D.series c = D.series b := by
    rw [show r = _ from rfl,mul_assoc,PowerSeries.inv_mul_cancel,mul_one]
    rw [← coeff_zero_eq_constantCoeff_apply, D.series_one]
    exact one_ne_zero
  have hfixed : Agree D.n (PowerSeries.map (qPow k x.Ω 1) r) r := by
    apply Agree.cancel (c := PowerSeries.map (qPow k x.Ω 1) (D.series c)) _
      (by rw [coeff_map,D.series_one,map_one])
    rw [← map_mul,he]
    apply (D.lang b).trans
    apply Agree.symm
    have h := (Agree.refl r).mul (D.lang c)
    rw [mul_left_comm r _ (D.series c),he] at h
    exact h
  have hcoeff (j : ℕ) : ∃ z : k, j ≤ D.n → f z = coeff j r := by
    by_cases hj : j ≤ D.n
    · have hh := hfixed j hj
      rw [coeff_map,qPow_apply,pow_one] at hh
      obtain ⟨z,hz⟩ := fixed_coeff k f _ hh
      exact ⟨z,fun _ => hz⟩
    exact ⟨0, fun h => (hj h).elim⟩
  choose d hd using hcoeff
  have hag : Agree D.n r (PowerSeries.map f (PowerSeries.mk d)) := by
    intro j hj
    rw [coeff_map,coeff_mk,hd j hj]
  refine ⟨PowerSeries.mk d, ?_, ?_⟩
  · apply f.injective
    rw [map_one,coeff_mk,hd 0 (Nat.zero_le _)]
    have h := congrArg (coeff 0) he
    rw [D.series_one,coeff_zero_eq_constantCoeff_apply,map_mul,
      ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
      D.series_one,mul_one] at h
    exact h
  · rw [← he]
    exact hag.mul (.refl _)

/-- Translation by a constant jet is induced by a map of the cover. -/
theorem translate (d : k⟦X⟧) (hd : coeff 0 d = 1) :
    ∃ u : D.T.A.S →ₐ[k[X]] D.T.A.S, ∀ (x : Point k[X]) (c : Fiber x D.T.A),
      Agree D.n (D.series (c.comp u))
        (PowerSeries.map (x.map.comp Polynomial.C) d * D.series c) := by
  letI : Nontrivial D.T.A.S :=
    (D.T.fiber_nonempty (genericPoint k[X])).some.toRingHom.domain_nontrivial
  letI : CharP D.T.A.S 3 :=
    CharP.of_ringHom_of_ne_zero (algebraMap k[X] D.T.A.S) 3 (by decide)
  let F := algebraMap k[X] D.T.A.S
  let m := PowerSeries.map (F.comp Polynomial.C) d
  let t := AlgHom.id k[X] D.T.A.S
  have hf : PowerSeries.map (qPow k D.T.A.S 1) m = m := by
    letI := Fintype.ofFinite k
    ext j
    rw [coeff_map,qPow_apply,pow_one]
    unfold m
    rw [coeff_map,← map_pow]
    apply congrArg (F.comp Polynomial.C)
    rw [Nat.card_eq_fintype_card,FiniteField.pow_card]
  have h0 : coeff 0 (PowerSeries.map F D.a) = 1 := by rw [coeff_map,D.ha,map_one]
  have hs : Sol (Nat.card k) D.n (F ∘ fun j => coeff j D.a)
      (fun j => coeff j (m * D.series t)) := by
    have ht : Sol (Nat.card k) D.n (fun j => coeff j (PowerSeries.map F D.a))
        (fun j => coeff j (m * D.series t)) := by
      apply (sol_iff k h0).mpr
      constructor
      · rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
          ← coeff_zero_eq_constantCoeff_apply,D.series_one,mul_one]
        exact (coeff_map _ _ d).trans (by rw [hd,map_one])
      rw [map_mul,hf,mul_left_comm (PowerSeries.map F D.a)]
      exact (Agree.refl _).mul (D.lang t)
    simpa only [coeff_map,Function.comp_def] using ht
  obtain ⟨u,hu⟩ := D.T.exists_map _ hs
  refine ⟨u, fun x c j hj => ?_⟩
  have hm : PowerSeries.map c.toRingHom m = PowerSeries.map (x.map.comp Polynomial.C) d := by
    ext i
    rw [coeff_map,coeff_map]
    unfold F
    rw [coeff_map,RingHom.comp_apply,RingHom.comp_apply]
    exact c.commutes _
  have ht : PowerSeries.map c.toRingHom (D.series t) = D.series c := by
    ext i
    rw [coeff_map,coeff_series,coeff_series]
    rfl
  rw [coeff_series, AlgHom.comp_apply,hu j hj,← hm,← ht,← map_mul,coeff_map]
  rfl

theorem ratio_path (p : Path x y) (b c : Fiber x D.T.A)
    (d : k⟦X⟧) (hd : coeff 0 d = 1) (h : Agree D.n (D.series b)
      (PowerSeries.map (x.map.comp Polynomial.C) d * D.series c)) :
    Agree D.n (D.series (p.app D.T.A b))
      (PowerSeries.map (y.map.comp Polynomial.C) d * D.series (p.app D.T.A c)) := by
  obtain ⟨u,hu⟩ := D.translate d hd
  have he : b = c.comp u := by
    apply D.T.ext
    intro j hj
    simpa only [coeff_series] using h.trans (hu x c).symm j hj
  rw [he,p.natural]
  exact hu y _

variable (ν : ContinuousQuasiChar k⸨X⸩)
  (hn : (canonicalLocalQuasiCharData _ ν).conductor ≤ D.n + 1)

/-- Evaluate the displacement of two geometric lifts. -/
def delta (b c : Fiber x D.T.A) : ℂˣ :=
  ν (seriesUnit (D.ratio b c).choose (D.ratio b c).choose_spec.1)

include hn

theorem delta_eq (b c : Fiber x D.T.A) (d : k⟦X⟧) (hd : coeff 0 d = 1)
    (h : Agree D.n (D.series b) (PowerSeries.map (x.map.comp Polynomial.C) d * D.series c)) :
    D.delta ν b c = ν (seriesUnit d hd) := by
  apply character_agree ν hn
  have hag := ((D.ratio b c).choose_spec.2.symm.trans h).cancel (D.series_one c)
  intro j hj
  apply (x.map.comp Polynomial.C).injective
  simpa only [coeff_map] using hag j hj

theorem delta_mul (b c d : Fiber x D.T.A) :
    D.delta ν b c * D.delta ν c d = D.delta ν b d := by
  let a := (D.ratio b c).choose
  let a' := (D.ratio c d).choose
  have ha : coeff 0 a = 1 := (D.ratio b c).choose_spec.1
  have ha' : coeff 0 a' = 1 := (D.ratio c d).choose_spec.1
  have h0 : coeff 0 (a*a') = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,ha,ha',mul_one]
  have h : Agree D.n (D.series b)
      (PowerSeries.map (x.map.comp Polynomial.C) (a*a') * D.series d) := by
    rw [map_mul,mul_assoc]
    exact (D.ratio b c).choose_spec.2.trans
      ((Agree.refl _).mul (D.ratio c d).choose_spec.2)
  rw [D.delta_eq ν hn b d _ h0 h]
  change ν (seriesUnit a ha) * ν (seriesUnit a' ha') = _
  rw [← map_mul]
  apply congrArg ν
  apply Units.ext
  exact (PowerSeries.coe_mul _ _).symm

theorem delta_path (p : Path x y) (b c : Fiber x D.T.A) :
    D.delta ν (p.app D.T.A b) (p.app D.T.A c) = D.delta ν b c :=
  D.delta_eq ν hn _ _ _ (D.ratio b c).choose_spec.1
    (D.ratio_path p b c _ (D.ratio b c).choose_spec.1 (D.ratio b c).choose_spec.2)

variable {K : Type} [Field K] [Finite K] [CharP K 3]

/-- The inverse Frobenius convention gives the norm, with positive sign. -/
theorem delta_frobenius (u : k[X] →+* K) (b : Fiber (geometricPoint u) D.T.A) :
    D.delta ν b ((frobenius u).app D.T.A b) =
      baseChange (u.comp Polynomial.C) ν
        (seriesUnit (PowerSeries.map u D.a) (by rw [coeff_map,D.ha,map_one])) := by
  let f := u.comp Polynomial.C
  let j := algebraMap K (AlgebraicClosure K)
  letI : Algebra k[X] (AlgebraicClosure K) := (j.comp u).toAlgebra
  let c : D.T.A.S →ₐ[k[X]] AlgebraicClosure K := (frobenius u).app D.T.A b
  let d := (D.ratio b c).choose
  let a := PowerSeries.map u D.a
  have ha : coeff 0 a = 1 := by rw [coeff_map,D.ha,map_one]
  symm
  apply norm_value f ν hn ha (D.ratio b c).choose_spec.1
  have he : PowerSeries.map (qPow k (AlgebraicClosure K) (constDegree f)) (D.series c) =
      D.series b := by
    ext r
    rw [coeff_map,qPow_apply,coeff_series,← card_const f]
    exact (frobenius_apply u D.T.A b (D.T.b r)).trans (D.coeff_series b r).symm
  have hf : Agree D.n (PowerSeries.map (qPow k (AlgebraicClosure K) 1) (D.series c))
      (PowerSeries.map j a * D.series c) := by
    rw [show a = _ from rfl,map_map]
    exact D.lang c
  have hh := iterate_lang k (constDegree f) _ _ hf
  rw [he,← map_period] at hh
  have hd : Agree D.n (D.series b) (PowerSeries.map j (PowerSeries.map f d) * D.series c) := by
    rw [map_map]
    exact (D.ratio b c).choose_spec.2
  have hg := (hh.symm.trans hd).cancel (D.series_one c)
  intro r hr
  apply j.injective
  simpa only [coeff_map] using hg r hr

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

/-- Monodromy of the Lang cover evaluated by a character on its finite
translation group. The coefficient homomorphism need not be continuous. -/
def line (e : ℂˣ →* B) (x : Point k[X]) : Character x B := by
  let b := (D.T.fiber_nonempty x).some
  let f := fun t : Equiv.Perm (Fiber x D.T.A) => e (D.delta ν b (t b))
  refine ⟨⟨⟨fun g => f (g.app D.T.A),?_⟩,?_⟩,?_⟩
  · change e (D.delta ν b b) = 1
    have h := D.delta_mul ν hn b b b
    rw [mul_eq_right] at h
    rw [h,map_one]
  · intro g h
    change e (D.delta ν b ((g*h).app D.T.A b)) =
      e (D.delta ν b (g.app D.T.A b)) * e (D.delta ν b (h.app D.T.A b))
    rw [Loop.mul_app,← D.delta_mul ν hn _ (g.app D.T.A b),
      D.delta_path ν hn,map_mul]
  · letI : TopologicalSpace (Equiv.Perm (Fiber x D.T.A)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber x D.T.A)) := ⟨rfl⟩
    exact Continuous.comp (f := fun g : Loop x => g.app D.T.A) (g := f)
      continuous_of_discreteTopology (Loop.continuous_app x _)

theorem line_value (e : ℂˣ →* B) (x : Point k[X]) (u : k[X] →+* K) :
    (D.line ν hn e x).value u =
      e (baseChange (u.comp Polynomial.C) ν
        (seriesUnit (PowerSeries.map u D.a) (by rw [coeff_map,D.ha,map_one]))) := by
  obtain ⟨p⟩ := path_exists x (geometricPoint u)
  let b := (D.T.fiber_nonempty x).some
  rw [Character.value_eq _ _ p]
  change e (D.delta ν b ((p.app D.T.A).symm
    ((frobenius u).app D.T.A (p.app D.T.A b)))) = _
  rw [← D.delta_path ν hn p,Equiv.apply_symm_apply,D.delta_frobenius ν hn]

end Data

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

theorem principal_evaluation (ν : ContinuousQuasiChar k⸨X⸩)
    (a : k[X]⟦X⟧) (ha : coeff 0 a = 1) (e : ℂˣ →* B) :
    WeilLine (k := k) (fun _ _ _ _ u => e (baseChange (u.comp Polynomial.C) ν
      (seriesUnit (PowerSeries.map u a) (by rw [coeff_map,ha,map_one])))) := by
  let n := (canonicalLocalQuasiCharData _ ν).conductor
  have hz : (Nat.card k : k[X]) = 0 := by
    rw [← map_natCast (Polynomial.C : k →+* k[X]),card_zero,map_zero]
  let D : Data k := ⟨n,a,ha,torsor Finite.one_lt_card hz _ n⟩
  have hn : n ≤ D.n + 1 := Nat.le_succ n
  apply (WeilLine.of_character (D.line ν hn e (genericPoint k[X]))).congr
  exact fun _ _ _ _ u => D.line_value ν hn e _ u

end AffineEtale.Lang

namespace Fourier

open AffineEtale.Lang

variable {k K : Type} [Field k] [Field K]

/-- Remove the parameter power and the constant leading coefficient
uniformly over the affine line. -/
theorem split_family_unit (H : k[X]⸨X⸩ˣ) :
    ∃ (z : k⸨X⸩ˣ) (a : k[X]⟦X⟧) (ha : coeff 0 a = 1),
      ∀ (L : Type) [Field L] (u : k[X] →+* L),
        specializeUnit u H =
          Units.map (WittLift.map (u.comp Polynomial.C)).toMonoidHom z *
          seriesUnit (PowerSeries.map u a) (by rw [coeff_map,ha,map_one]) := by
  obtain ⟨b,hb⟩ := leading_constant H
  let x := (H : k[X]⸨X⸩)
  let a := PowerSeries.C (Polynomial.C ((b : k)⁻¹)) * x.powerSeriesPart
  let z : k⸨X⸩ˣ := Units.mk0 (HahnSeries.single x.order (b : k))
    (HahnSeries.single_ne_zero b.ne_zero)
  have ha : coeff 0 a = 1 := by
    rw [show a = _ from rfl,coeff_C_mul,LaurentSeries.powerSeriesPart_coeff,Nat.cast_zero,
      add_zero,← HahnSeries.leadingCoeff_eq,hb,← map_mul,inv_mul_cancel₀ b.ne_zero,map_one]
  refine ⟨z,a,ha,fun L _ u => ?_⟩
  apply Units.ext
  rw [specializeUnit_val,Units.val_mul,seriesUnit_val,Units.coe_map]
  change WittLift.map u x =
    WittLift.map (u.comp Polynomial.C) (HahnSeries.single x.order (b : k)) *
      (PowerSeries.map u a : L⸨X⸩)
  have he : x = HahnSeries.single x.order (Polynomial.C (b : k)) * (a : k[X]⸨X⸩) := by
    unfold a
    rw [PowerSeries.coe_mul,HahnSeries.ofPowerSeries_C,HahnSeries.C_apply,
      ← mul_assoc,HahnSeries.single_mul_single,add_zero,← map_mul,
      mul_inv_cancel₀ b.ne_zero,map_one,LaurentSeries.single_order_mul_powerSeriesPart]
  conv_lhs => rw [he,map_mul,Lang.map_power]
  congr 1
  ext i
  rw [WittLift.map_coeff,WittLift.map_coeff,HahnSeries.coeff_single,HahnSeries.coeff_single]
  split <;> simp

variable [Finite k] [Finite K]

theorem baseChange_image (f : k →+* K) (ν : ContinuousQuasiChar k⸨X⸩) (z : k⸨X⸩ˣ) :
    baseChange f ν (Units.map (WittLift.map f).toMonoidHom z) = ν z ^ constDegree f := by
  rw [baseChange_apply,← map_pow]
  apply congrArg ν
  apply Units.ext
  rw [coe_normUnits,norm_apply,Units.val_pow_eq_pow_val]
  change Algebra.norm k⸨X⸩ (algebraMap k⸨X⸩ (Extension f) (z : k⸨X⸩)) = _
  rw [Algebra.norm_algebraMap,Extension.degree]

/-- Evaluation of the norm-pulled character on a regular invertible
Laurent family is the Frobenius function of a lisse Weil line. -/
theorem constant_evaluation [CharP k 3] {B : Type*} [CommGroup B] [TopologicalSpace B]
    (ν : ContinuousQuasiChar k⸨X⸩) (H : k[X]⸨X⸩ˣ) (e : ℂˣ →* B) :
    WeilLine (k := k) (fun _ _ _ _ y =>
      e (baseChange (y.comp Polynomial.C) ν (specializeUnit y H))) := by
  obtain ⟨z,a,ha,h⟩ := split_family_unit H
  obtain ⟨c,χ,hχ⟩ := principal_evaluation ν a ha e
  refine ⟨e (ν z) * c,χ,?_⟩
  intro L _ _ _ y
  dsimp only
  rw [h L y,map_mul,baseChange_image,map_mul,map_pow,mul_pow,mul_assoc]
  exact congrArg (_ * ·) (hχ L y)

end Fourier
end
end GL3LLC
