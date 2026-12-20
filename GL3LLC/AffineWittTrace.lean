import GL3LLC.AffineArtinSchreier
import GL3LLC.WittReciprocity
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Trace and the additive character of truncated Witt vectors

We describe the trace by its image in the Witt ring of the finite
field. The prime subring is exactly the fixed ring of Frobenius.
A telescoping sum computes the trace of a Frobenius difference.
-/

namespace GL3LLC.AffineEtale.ASW
open WittPolar
noncomputable section

abbrev W (d : ℕ) (R : Type) := TruncatedWittVector 3 d R
variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S] [CharP R 3] [CharP S 3]

def F (d : ℕ) (R : Type) [CommRing R] [CharP R 3] : W d R →+* W d R :=
  mapW d (_root_.frobenius R 3)

def Fr (i : ℕ) (x : W d R) : W d R :=
  mapW d (iterateFrobenius R 3 i) x

def traceSum (n : ℕ) (x : W d R) : W d R :=
  ∑ i ∈ Finset.range n, Fr i x

def constW (R : Type) [CommRing R] [CharP R 3] (d : ℕ) :
    W d (ZMod 3) →+* W d R := mapW d (AS.prime R)

omit [CharP R 3] [CharP S 3] in
theorem mapW_inj (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (mapW d f) := by
  intro x y h
  ext1 i
  exact hf (congrArg (TruncatedWittVector.coeff i) h)

theorem constW_injective (R : Type) [CommRing R] [CharP R 3] [Nontrivial R] (d : ℕ) :
    Function.Injective (constW R d) :=
  mapW_inj (AS.prime R) (AS.prime R).injective

theorem constW_map (f : R →+* S) (z : W d (ZMod 3)) :
    mapW d f (constW R d z) = constW S d z := by
  have e : f.comp (AS.prime R) = AS.prime S := Subsingleton.elim _ _
  ext1 i
  exact DFunLike.congr_fun e (z.coeff i)

theorem F_constW (z : W d (ZMod 3)) : F d R (constW R d z) = constW R d z :=
  constW_map (_root_.frobenius R 3) z

theorem Fr_coeff (i : ℕ) (x : W d R) (j : Fin d) :
    (Fr i x).coeff j = x.coeff j ^ 3^i := rfl

theorem Fr_map (f : R →+* S) (i : ℕ) (x : W d R) :
    Fr i (mapW d f x) = mapW d f (Fr i x) := by
  ext1
  rw [Fr_coeff,mapW_coeff,mapW_coeff,Fr_coeff,map_pow]

theorem F_map (f : R →+* S) (x : W d R) :
    F d S (mapW d f x) = mapW d f (F d R x) := Fr_map f 1 x

theorem traceSum_map (f : R →+* S) (n : ℕ) (x : W d R) :
    traceSum n (mapW d f x) = mapW d f (traceSum n x) := by
  simp only [traceSum,Fr_map,map_sum]

theorem traceSum_sub (n : ℕ) (x : W d R) :
    traceSum n (F d R x - x) = Fr n x - x := by
  have he (i : ℕ) : Fr i (F d R x - x) = Fr (i+1) x - Fr i x := by
    unfold Fr
    rw [map_sub]
    congr 1
    apply TruncatedWittVector.ext
    intro j
    change (x.coeff j ^ 3) ^ 3 ^ i = x.coeff j ^ 3 ^ (i+1)
    rw [← pow_mul,pow_succ' 3 i]
  have hz : Fr 0 x = x := by
    ext1 j
    rw [Fr_coeff,pow_zero,pow_one]
  simp only [traceSum,he,Finset.sum_range_sub (fun i => Fr i x),hz]

variable {Ω : Type} [Field Ω] [CharP Ω 3]

theorem fixed (z : W d Ω) (hz : F d Ω z = z) : ∃ t : W d (ZMod 3), constW Ω d t = z := by
  have hc (i : Fin d) : ∃ a : ZMod 3, AS.prime Ω a = z.coeff i := by
    have h : z.coeff i ^ 3 = z.coeff i := congrArg (TruncatedWittVector.coeff i) hz
    set u := z.coeff i
    have he : u * (u - 1) * (u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp he with h'|h'
    · rcases mul_eq_zero.mp h' with h'|h'
      · exact ⟨0,(map_zero _).trans h'.symm⟩
      exact ⟨1,(map_one _).trans (sub_eq_zero.mp h').symm⟩
    · exact ⟨-1,by rw [map_neg,map_one,eq_neg_of_add_eq_zero_left h']⟩
  choose b hb using hc
  exact ⟨TruncatedWittVector.mk 3 b,TruncatedWittVector.ext hb⟩

section Finite

variable (K : Type) [Field K] [CharP K 3] [Finite K]

def degree : ℕ := letI := ZMod.algebra K 3; Module.finrank (ZMod 3) K

theorem card : Nat.card K = 3 ^ degree K := by
  letI := ZMod.algebra K 3
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3),Nat.card_zmod]
  rfl

theorem finite_frob (x : W d K) : Fr (degree K) x = x := by
  letI := Fintype.ofFinite K
  ext1 i
  rw [Fr_coeff,← card, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card _

theorem exists_trace (x : W d K) :
    ∃ t : W d (ZMod 3), constW K d t = traceSum (degree K) x := by
  apply fixed
  apply sub_eq_zero.mp
  rw [show F d K (traceSum (degree K) x) - traceSum (degree K) x =
      traceSum (degree K) (F d K x - x) from ?_,traceSum_sub,finite_frob,sub_self]
  simp only [traceSum,map_sum,Fr,← Finset.sum_sub_distrib,map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F_map]

def trace (x : W d K) : W d (ZMod 3) := (exists_trace K x).choose

theorem trace_spec (x : W d K) : constW K d (trace K x) = traceSum (degree K) x :=
  (exists_trace K x).choose_spec

/-- The additive trace is characterized by its
image after unramified scalar extension. -/
theorem trace_unique (x : W d K) (t : W d (ZMod 3))
    (ht : constW K d t = traceSum (degree K) x) : t = trace K x :=
  constW_injective K _ (ht.trans (trace_spec K x).symm)

end Finite

open ResidualCharThree

def additive (d : ℕ) : AddChar (W d (ZMod 3)) ℂˣ :=
  finiteAddCharToUnits (ZMod.stdAddChar.compAddMonoidHom
    (TruncatedWittVector.zmodEquivTrunc 3 d).symm.toAddEquiv.toAddMonoidHom)

theorem additive_neg (n z : ℕ) :
    (additive (n+1) (-(z : W (n+1) (ZMod 3))) : ℂ) = phase n z := by
  change ZMod.stdAddChar ((TruncatedWittVector.zmodEquivTrunc 3 (n+1)).symm
    (-(z : W (n+1) (ZMod 3)))) = _
  rw [map_neg,map_natCast,← Int.cast_natCast,← Int.cast_neg,ZMod.stdAddChar_coe]
  simp [phase]

end
end GL3LLC.AffineEtale.ASW
