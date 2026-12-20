import GL3LLC.AffineWeilLine
import GL3LLC.LaurentResidueCharacter
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.Finite.Trace

/-!
# The Artin–Schreier line in characteristic three

The finite étale algebra for Z³ − Z = a carries the translations by
the prime field. Naturality of paths makes differences of lifts
invariant. The resulting rank-one character is continuous and its
geometric Frobenius value is computed on the actual torsor.
-/

open Polynomial LanglandsFirstMainLemma
namespace GL3LLC.AffineEtale.AS
open ResidualCharThree CubicResidueData
noncomputable section
variable {R : Type} [CommRing R] [CharP R 3] [IsDomain R]

omit [CharP R 3] in
def poly (a : R) : R[X] := X^3 - (X + C a)

omit [CharP R 3] in
theorem degree_poly (a : R) : (poly a).degree = 3 := by
  rw [poly,degree_sub_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt
      (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))

omit [CharP R 3] [IsDomain R] in
theorem monic (a : R) : (poly a).Monic :=
  monic_X_pow_sub ((degree_add_le _ _).trans_lt
    (max_lt (degree_X_le.trans_lt (by norm_num)) (degree_C_le.trans_lt (by norm_num))))

omit [IsDomain R] in
theorem etale (a : R) : Algebra.Etale R (AdjoinRoot (poly a)) := by
  let P : StandardEtalePair R :=
    ⟨poly a,monic a,1,-1,0,0,by
      rw [poly,derivative_sub,derivative_X_pow,derivative_add,derivative_X,derivative_C,
        CharP.cast_eq_zero R 3]
      simp⟩
  have hp : P.HasMap (AdjoinRoot.root (poly a)) :=
    ⟨by rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self,by simp [P]⟩
  let e : P.Ring ≃ₐ[R] AdjoinRoot (poly a) := AlgEquiv.ofAlgHom
    (P.lift _ hp)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R P.Ring) P.X P.hasMap_X.1)
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply,AdjoinRoot.liftAlgHom_root,
      StandardEtalePair.lift_X]; rfl))
    (P.hom_ext (by rw [AlgHom.comp_apply, StandardEtalePair.lift_X,
      AdjoinRoot.liftAlgHom_root]; rfl))
  exact Algebra.Etale.of_equiv e

def cover (a : R) : Cover R where
  S := AdjoinRoot (poly a)
  finite := (AdjoinRoot.powerBasis' (monic a)).finite
  etale := etale a

def root (a : R) : (cover a).S := AdjoinRoot.root (poly a)

omit [IsDomain R] in
theorem equation (a : R) :
    root a ^ 3 = root a + algebraMap R (cover a).S a := by
  have h : aeval (root a) (poly a) = 0 :=
    (AdjoinRoot.aeval_eq (poly a)).trans (AdjoinRoot.mk_self)
  rwa [poly,map_sub,map_pow,map_add,aeval_X,aeval_C,sub_eq_zero] at h

omit [IsDomain R] in
theorem lift {S : Type} [CommRing S] [Algebra R S] (a : R) (z : S)
    (h : z^3 = z + algebraMap R S a) :
    ∃ t : (cover a).S →ₐ[R] S, t (root a) = z := by
  have he : aeval z (poly a) = 0 := by
    rw [poly,map_sub,map_pow,map_add,aeval_X,aeval_C,h,sub_self]
  exact ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId R S) z he,
    AdjoinRoot.liftAlgHom_root _ _ _ _⟩

omit [IsDomain R] in
theorem fiber_nonempty (a : R) (x : Point R) : Nonempty (Fiber x (cover a)) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (poly (x.map a)) (by rw [degree_poly]; norm_num)
  simp only [IsRoot.def,poly,eval_sub,eval_pow,eval_add,eval_X,eval_C,sub_eq_zero] at hz
  obtain ⟨b,_⟩ := lift a z hz
  exact ⟨b⟩

def prime (R : Type) [CommRing R] [CharP R 3] : ZMod 3 →+* R :=
  letI := ZMod.algebra R 3
  algebraMap _ _

theorem translate (a : R) (t : ZMod 3) :
    ∃ h : (cover a).S →ₐ[R] (cover a).S,
      h (root a) = root a + algebraMap R (cover a).S (prime R t) := by
  letI : CharP (cover a).S 3 := charP_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero (f := poly a) (by rw [degree_poly];norm_num)) 3
  apply lift
  rw [add_pow_char,equation,← map_pow,← map_pow,ZMod.pow_card,add_right_comm]

variable {a : R} {x y : Point R}

omit [IsDomain R] in
theorem fiber_eq (b : Fiber x (cover a)) : b (root a) ^ 3 = b (root a) + x.map a := by
  rw [← map_pow,equation,map_add,b.commutes]
  rfl

theorem shift (b c : Fiber x (cover a)) :
    ∃ t : ZMod 3, b (root a) = c (root a) + x.map (prime R t) := by
  letI : CharP x.Ω 3 := CharP.of_ringHom_of_ne_zero x.map 3 (by decide)
  let z := b (root a) - c (root a)
  have hz : z ^ 3 = z := by
    rw [show z = _ from rfl,sub_pow_char,fiber_eq,fiber_eq,add_sub_add_right_eq_sub]
  have he : z * (z-1) * (z+1) = 0 := by
    rw [show z * (z-1) * (z+1) = z^3-z by ring,hz,sub_self]
  rcases mul_eq_zero.mp he with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact ⟨0,by simpa using sub_eq_zero.mp h⟩
    · refine ⟨1,?_⟩
      rw [map_one,map_one,add_comm]
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  · refine ⟨-1,?_⟩
    rw [map_neg,map_one,map_neg,map_one,add_comm]
    exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h)

theorem shift_path (p : Path x y) (b c : Fiber x (cover a)) (t : ZMod 3)
    (ht : b (root a) = c (root a) + x.map (prime R t)) :
    p.app (cover a) b (root a) = p.app (cover a) c (root a) + y.map (prime R t) := by
  obtain ⟨h,hh⟩ := translate a t
  have hb : b = c.comp h := by
    apply AdjoinRoot.algHom_ext
    change b (root a) = (c.comp h) (root a)
    rw [AlgHom.comp_apply,hh,map_add,c.commutes,ht]
    rfl
  rw [hb,p.natural, AlgHom.comp_apply,hh,map_add,AlgHom.commutes]
  rfl

def displacement (b c : Fiber x (cover a)) : ZMod 3 := (shift b c).choose

theorem displacement_eq (b c : Fiber x (cover a)) (t : ZMod 3) :
    displacement b c = t ↔ b (root a) = c (root a) + x.map (prime R t) := by
  constructor
  · rintro rfl
    exact (shift b c).choose_spec
  intro ht
  apply (x.map.comp (prime R)).injective
  apply add_left_cancel (a := c (root a))
  exact (shift b c).choose_spec.symm.trans ht

theorem displacement_add (b c d : Fiber x (cover a)) :
    displacement b c + displacement c d = displacement b d := by
  symm
  rw [displacement_eq,map_add,map_add,← add_assoc,add_right_comm]
  rw [← (displacement_eq c d _).mp rfl,← (displacement_eq b c _).mp rfl]

theorem displacement_path (p : Path x y) (b c : Fiber x (cover a)) :
    displacement (p.app (cover a) b) (p.app (cover a) c) = displacement b c :=
  (displacement_eq _ _ _).mpr (shift_path p b c _ (shift b c).choose_spec)

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

def line (a : R) (x : Point R) (ψ : AddChar (ZMod 3) B) : Character x B := by
  let b := (fiber_nonempty a x).some
  let f := fun e : Equiv.Perm (Fiber x (cover a)) => ψ (displacement b (e b))
  refine ⟨⟨⟨fun g => f (g.app (cover a)),?_⟩,?_⟩,?_⟩
  · change ψ (displacement b b) = 1
    rw [(displacement_eq b b 0).mpr (by simp),ψ.map_zero_eq_one]
  · intro g h
    change ψ (displacement b ((g*h).app (cover a) b)) =
      ψ (displacement b (g.app (cover a) b)) * ψ (displacement b (h.app (cover a) b))
    rw [Loop.mul_app,← displacement_add _ (g.app (cover a) b),
      displacement_path,ψ.map_add_eq_mul]
  · letI : TopologicalSpace (Equiv.Perm (Fiber x (cover a))) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber x (cover a))) := ⟨rfl⟩
    exact Continuous.comp (f := fun g : Loop x => g.app (cover a)) (g := f)
      continuous_of_discreteTopology (Loop.continuous_app x _)

variable {K : Type} [Field K] [Finite K] [CharP K 3]

theorem trace_shift (u : R →+* K) (b : Fiber (geometricPoint u) (cover a)) :
    displacement b ((frobenius u).app (cover a) b) = absoluteTraceThree K (u a) := by
  letI := ZMod.algebra K 3
  let z : AlgebraicClosure K := (frobenius u).app (cover a) b (root a)
  have h0 : z ^ 3 = z + algebraMap K (AlgebraicClosure K) (u a) :=
    fiber_eq ((frobenius u).app (cover a) b)
  have h (n : ℕ) : z ^ 3 ^ n = z + algebraMap K (AlgebraicClosure K)
      (∑ i ∈ Finset.range n, (u a) ^ 3 ^ i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_mul,h0,add_pow_expChar_pow,ih,Finset.sum_range_succ,map_add,
        map_pow, add_assoc]
  have hc : Nat.card K = 3 ^ Module.finrank (ZMod 3) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3),Nat.card_eq_fintype_card,ZMod.card]
  have ht := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) K (u a)
  rw [Nat.card_eq_fintype_card,ZMod.card] at ht
  have hu (t : ZMod 3) : u (prime R t) = algebraMap (ZMod 3) K t := by
    have hh : u.comp (prime R) = algebraMap (ZMod 3) K := Subsingleton.elim _ _
    exact DFunLike.congr_fun hh t
  rw [displacement_eq]
  change (b (root a) : AlgebraicClosure K) =
    z + algebraMap K (AlgebraicClosure K) (u (prime R (Algebra.trace (ZMod 3) K (u a))))
  rw [hu,ht,← h,← hc]
  exact (frobenius_apply u (cover a) b (root a)).symm

/-- The arithmetic action is retained when changing the geometric
point. In the chosen positive convention the displacement from the
inverse Frobenius translate to the original lift is the trace. -/
theorem value (a : R) (x : Point R) (ψ : AddChar (ZMod 3) B) (u : R →+* K) :
    (line a x ψ).value u = ψ (absoluteTraceThree K (u a)) := by
  obtain ⟨p⟩ := path_exists x (geometricPoint u)
  let b := (fiber_nonempty a x).some
  rw [Character.value_eq _ _ p]
  change ψ (displacement b ((p.app (cover a)).symm
    ((frobenius u).app (cover a) (p.app (cover a) b)))) = _
  rw [← displacement_path p,Equiv.apply_symm_apply,trace_shift]

variable {k : Type} [Field k] [CharP k 3]

theorem weilLine (a : k[X]) (ψ : AddChar (ZMod 3) B) :
    WeilLine (k := k) (fun L _ _ _ u => ψ (absoluteTraceThree L (u a))) := by
  apply (WeilLine.of_character (line a (genericPoint k[X]) ψ)).congr
  exact fun _ _ _ _ u => value _ _ _ u

theorem trace_character (a : k[X]) (e : ℂˣ →* B) :
    WeilLine (k := k) (fun L _ _ _ u =>
      e (absoluteTraceAddCharThreeUnits L standardPsi0 (u a))) := by
  let ψ : AddChar (ZMod 3) B :=
    { toFun := fun t => e (finiteAddCharToUnits standardPsi0 t)
      map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,map_one]
      map_add_eq_mul' := fun _ _ => by rw [AddChar.map_add_eq_mul,map_mul] }
  exact weilLine a ψ

end
end GL3LLC.AffineEtale.AS
