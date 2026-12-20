import GL3LLC.AffineWeilLine
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Finite étale Lang covers on principal power series

At each new degree of the series the next coefficient solves an equation
of the form Z^q - Z = a. The finite étale algebra formed at this step
represents all choices of this coefficient over the preceding cover.
-/

open Polynomial
namespace GL3LLC.AffineEtale.Lang
noncomputable section

variable {R : Type} [CommRing R] {q : ℕ}

private def poly (q : ℕ) (a : R) : R[X] := X^q - (X + C a)

private theorem degree_poly [Nontrivial R] (hq : 1 < q) (a : R) :
    (poly q a).degree = q := by
  rw [poly,degree_sub_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact (degree_add_le _ _).trans_lt
    (max_lt (degree_X_le.trans_lt (by exact_mod_cast hq))
      (degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_of_lt hq)))

private theorem monic (hq : 1 < q) (a : R) : (poly q a).Monic :=
  monic_X_pow_sub ((degree_add_le _ _).trans_lt
    (max_lt (degree_X_le.trans_lt (by exact_mod_cast hq))
      (degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_of_lt hq))))

private theorem etale (hq : 1 < q) (hzero : (q : R) = 0) (a : R) :
    Algebra.Etale R (AdjoinRoot (poly q a)) := by
  let P : StandardEtalePair R :=
    ⟨poly q a,monic hq a,1,-1,0,0,by
      rw [poly,derivative_sub,derivative_X_pow,derivative_add,derivative_X,derivative_C,hzero]
      simp⟩
  have hp : P.HasMap (AdjoinRoot.root (poly q a)) :=
    ⟨by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self,by simp [P]⟩
  let e : P.Ring ≃ₐ[R] AdjoinRoot (poly q a) := AlgEquiv.ofAlgHom
    (P.lift _ hp)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R P.Ring) P.X P.hasMap_X.1)
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply,AdjoinRoot.liftAlgHom_root,
      StandardEtalePair.lift_X]; rfl))
    (P.hom_ext (by rw [AlgHom.comp_apply, StandardEtalePair.lift_X,
      AdjoinRoot.liftAlgHom_root]; rfl))
  exact Algebra.Etale.of_equiv e

private theorem equation (q : ℕ) (a : R) :
    AdjoinRoot.root (poly q a) ^ q =
      AdjoinRoot.root (poly q a) + AdjoinRoot.of (poly q a) a := by
  have h : aeval (AdjoinRoot.root (poly q a)) (poly q a) = 0 :=
    (AdjoinRoot.aeval_eq (poly q a)).trans (AdjoinRoot.mk_self)
  rwa [poly,map_sub,map_pow,map_add,aeval_X,aeval_C,sub_eq_zero] at h

private theorem root_exists {S : Type} [Field S] [IsAlgClosed S] (hq : 1 < q) (a : S) :
    ∃ z : S, z ^ q = z + a := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (poly q a)
    (by rw [degree_poly hq]; exact_mod_cast (Nat.zero_lt_of_lt hq).ne')
  simp only [IsRoot.def,poly,eval_sub,eval_pow,eval_add,eval_X,eval_C,sub_eq_zero] at hz
  exact ⟨z,hz⟩

/-- The equations of Frobenius on a jet with prescribed constant term one.
Here h denotes the coefficients of the multiplier of the Lang equation. -/
def Sol (q n : ℕ) (h b : ℕ → R) : Prop :=
  b 0 = 1 ∧ ∀ j ≤ n, b j ^ q = b j + ∑ t ∈ Finset.range j, h (j - t) * b t

variable {S : Type} [CommRing S] {n : ℕ} {h b : ℕ → R}

theorem Sol.map (hb : Sol q n h b) (f : R →+* S) :
    Sol q n (f ∘ h) (f ∘ b) := by
  refine ⟨by simp [hb.1],fun j hj => ?_⟩
  simpa [map_sum] using congrArg f (hb.2 j hj)

private theorem sol_step {c : ℕ → S} (hb : Sol q n h b) (f : R →+* S)
    (hc : ∀ j ≤ n, c j = f (b j))
    (he : c (n+1)^q = c (n+1) + f (∑ t ∈ Finset.range (n+1), h (n+1-t) * b t)) :
    Sol q (n+1) (f ∘ h) c := by
  refine ⟨by rw [hc 0 (by omega),hb.1,map_one],fun j hj => ?_⟩
  have hs : (∑ t ∈ Finset.range j, (f ∘ h) (j-t) * c t) =
      f (∑ t ∈ Finset.range j, h (j-t) * b t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [hc t (by omega),map_mul,Function.comp_apply]
  rw [hs]
  rcases hj.eq_or_lt with rfl|hj
  · exact he
  rw [hc j (by omega), ← map_pow,hb.2 j (by omega),map_add]

/-- A finite étale algebra representing the solutions of the Lang equation
through degree n, with a lift above every geometric point. -/
structure Torsor (q n : ℕ) (h : ℕ → R) where
  A : Cover R
  b : ℕ → A.S
  sol : Sol q n (algebraMap R A.S ∘ h) b
  exists_map : ∀ {S : Type} [CommRing S] [Algebra R S] (c : ℕ → S),
    Sol q n (algebraMap R S ∘ h) c →
    ∃ f : A.S →ₐ[R] S, ∀ j ≤ n, f (b j) = c j
  ext : ∀ {S : Type} [CommRing S] [Algebra R S] (f g : A.S →ₐ[R] S),
    (∀ j ≤ n, f (b j) = g (b j)) → f = g
  fiber_nonempty : ∀ x : Point R, Nonempty (Fiber x A)

private theorem adjoin_lift {A : Type} [CommRing A] [Algebra R A] [Algebra R S]
    (a : A) (f : A →ₐ[R] S) (z : S) (hz : z ^ q = z + f a) :
    ∃ g : AdjoinRoot (poly q a) →ₐ[R] S,
      (∀ u, g (AdjoinRoot.of _ u) = f u) ∧ g (AdjoinRoot.root _) = z := by
  have he : eval₂ f.toRingHom z (poly q a) = 0 := by
    rw [poly,eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,eval₂_C,hz]
    exact sub_self _
  let g : AdjoinRoot (poly q a) →ₐ[R] S :=
    { AdjoinRoot.lift f.toRingHom z he with
      commutes' := fun r => by
        rw [AdjoinRoot.algebraMap_eq',RingHom.comp_apply]
        exact (AdjoinRoot.lift_of he).trans (f.commutes r) }
  exact ⟨g,fun _ => AdjoinRoot.lift_of he, AdjoinRoot.lift_root he⟩

/-- Construct the Lang cover by adjoining its coefficients in order. -/
def torsor (hq : 1 < q) (hzero : (q : R) = 0) (h : ℕ → R) (n : ℕ) :
    Torsor q n h := by
  induction n with
  | zero =>
    let A : Cover R := { S := R }
    refine ⟨A,fun _ => 1,?_,?_,?_,?_⟩
    · exact ⟨rfl,fun j hj => by simp [Nat.eq_zero_of_le_zero hj]⟩
    · intro S _ _ c hc
      exact ⟨Algebra.ofId R S, fun j hj => by
        change algebraMap R S 1 = _
        rw [Nat.eq_zero_of_le_zero hj,hc.1,map_one]⟩
    · intro S _ _ f g _
      exact AlgHom.ext fun r => (f.commutes r).trans (g.commutes r).symm
    · exact fun x => ⟨Algebra.ofId R x.Ω⟩
  | succ n T =>
    let a : T.A.S := ∑ t ∈ Finset.range (n+1), algebraMap R T.A.S (h (n+1-t)) * T.b t
    let P := poly q a
    letI : Module.Finite T.A.S (AdjoinRoot P) := (AdjoinRoot.powerBasis' (monic hq a)).finite
    letI : Algebra.Etale T.A.S (AdjoinRoot P) := etale hq
      (by rw [← map_natCast (algebraMap R T.A.S),hzero,map_zero]) a
    let A : Cover R :=
      { S := AdjoinRoot P
        finite := Module.Finite.trans T.A.S _
        etale := Algebra.Etale.comp R T.A.S _ }
    let b : ℕ → A.S := fun j =>
      if j = n+1 then AdjoinRoot.root P else AdjoinRoot.of P (T.b j)
    have bprev (j : ℕ) (hj : j ≤ n) : b j = AdjoinRoot.of P (T.b j) :=
      if_neg (by omega)
    have bnext : b (n+1) = AdjoinRoot.root P := if_pos rfl
    let inc : T.A.S →ₐ[R] A.S := IsScalarTower.toAlgHom R T.A.S (AdjoinRoot P)
    refine ⟨A,b,?_,?_,?_,?_⟩
    · exact sol_step T.sol (AdjoinRoot.of P) bprev (by rw [bnext]; exact equation q a)
    · intro S _ _ c hc
      obtain ⟨f,hf⟩ := T.exists_map c ⟨hc.1,fun j hj => hc.2 j (by omega)⟩
      have he : c (n+1) ^ q = c (n+1) + f a := by
        rw [hc.2 (n+1) le_rfl]
        unfold a
        rw [map_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [map_mul,f.commutes,hf t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))]
        rfl
      obtain ⟨g,hg,hz⟩ := adjoin_lift a f _ he
      refine ⟨g, fun j hj => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · rw [bnext]; exact hz
      rw [bprev j (by omega)]
      exact (hg _).trans (hf _ (by omega))
    · intro S _ _ f g he
      have hh : f.comp inc = g.comp inc := T.ext _ _ fun j hj => by
        have hh := he j (by omega)
        rw [bprev j hj] at hh
        exact hh
      have hr := he (n+1) le_rfl
      rw [bnext] at hr
      have hfg : f.toRingHom = g.toRingHom :=
        AdjoinRoot.ringHom_ext (p := P) (congrArg AlgHom.toRingHom hh) hr
      exact AlgHom.ext fun t => DFunLike.congr_fun hfg t
    · intro x
      obtain ⟨f⟩ := T.fiber_nonempty x
      obtain ⟨z,hz⟩ := root_exists hq (f a)
      obtain ⟨g,_⟩ := adjoin_lift a f _ hz
      exact ⟨g⟩

end
end GL3LLC.AffineEtale.Lang
