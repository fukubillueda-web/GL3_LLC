import GL3LLC.WittReciprocity
import GL3LLC.LaurentWittLift

/-!
# The relative Witt differential of the cubic deformation

Taking Laurent derivatives over the coefficient ring treats the family
parameter as a constant. A shifted Teichmüller monomial gives a single
term in the relative differential. Its coefficient specializes along
any ring homomorphism.
-/

open scoped LaurentSeries

namespace GL3LLC.WittPolar

open HahnSeries

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

section Differential

variable {n : ℕ}

/-- Witt differential relative to the Laurent coefficient ring. -/
def relativeD (a : TruncatedWittVector 3 (n+1) R⸨X⸩) : R⸨X⸩ :=
  WittDifferential.truncatedD (WittLift.derivation R) n a

theorem relativeD_eq_sum (a : TruncatedWittVector 3 (n+1) R⸨X⸩) :
    relativeD a = ∑ i : Fin (n+1), a.coeff i ^ (3 ^ (n-i.val)-1) *
      WittLift.derivation R (a.coeff i) :=
  WittDifferential.truncatedD_apply (WittLift.derivation R) n a

theorem relativeD_add (a b : TruncatedWittVector 3 (n+1) R⸨X⸩) :
    relativeD (a+b) = relativeD a + relativeD b :=
  WittDifferential.truncatedD_add _ n a b

@[simp] theorem relativeD_zero : relativeD (0 : TruncatedWittVector 3 (n+1) R⸨X⸩) = 0 :=
  map_zero (WittDifferential.truncatedD (WittLift.derivation R) n)

theorem relativeD_eq_D {k : Type} [Field k] (a : Vector k n) :
    relativeD a = D a := rfl

/-- Specialization of the coefficient ring commutes with the relative differential. -/
theorem relativeD_map (f : R →+* S) (a : TruncatedWittVector 3 (n+1) R⸨X⸩) :
    relativeD (mapW (n+1) (WittLift.map f) a) = WittLift.map f (relativeD a) := by
  rw [relativeD_eq_sum, relativeD_eq_sum, map_sum]
  simp only [mapW_coeff, map_mul, map_pow, WittLift.map_derivation]

end Differential

section Term

variable (n e l : ℕ) (x : R)

/-- The monomial added in the coordinate at distance e from the end. -/
def spike : TruncatedWittVector 3 (n+1) R⸨X⸩ :=
  TruncatedWittVector.mk 3 fun i => if i.val = n-e then single (-(l:ℤ)) x else 0

theorem spike_coeff (i : Fin (n+1)) :
    (spike n e l x).coeff i = if i.val = n-e then single (-(l:ℤ)) x else 0 := rfl

theorem spike_eq_verschiebung :
    spike n e l x = WittVector.truncate (n+1)
      (WittVector.verschiebung^[n-e] (WittVector.teichmuller 3 (single (-(l:ℤ)) x))) := by
  ext1 i
  rw [spike_coeff, WittVector.coeff_truncate]
  let y := WittVector.teichmuller 3 (single (-(l:ℤ)) x)
  rcases lt_trichotomy i.val (n-e) with h | h | h
  · rw [if_neg h.ne, WittVector.iterate_verschiebung_coeff_eq_zero _ h]
  · rw [if_pos h,h]
    simpa only [zero_add, y, WittVector.teichmuller_coeff_zero] using
      (WittVector.iterate_verschiebung_coeff y (n-e) 0).symm
  rw [if_neg h.ne']
  have hz := WittVector.iterate_verschiebung_coeff y (n-e) (i.val-(n-e))
  rw [Nat.sub_add_cancel h.le, WittVector.teichmuller_coeff_pos _ _ _ (by omega)] at hz
  exact hz.symm

theorem spike_map (f : R →+* S) (n e l : ℕ) (x : R) :
    mapW (n+1) (WittLift.map f) (spike n e l x) = spike n e l (f x) := by
  ext1 i
  rw [mapW_coeff, spike_coeff, spike_coeff]
  split
  · ext j
    rw [WittLift.map_coeff, coeff_single, coeff_single]
    split <;> simp
  exact map_zero _

@[simp] theorem spike_zero : spike n e l (0 : R) = 0 := by
  ext1 i
  simp [spike_coeff]

variable (he : e ≤ n) (m : ℕ) (hm : m-1 = 3^e * l)

include he hm in
theorem spike_fil (i : Fin (n+1)) :
    -((m-1:ℕ):ℤ) ≤ (3:ℤ)^(n-i.val) * ((spike n e l x).coeff i).order := by
  rw [spike_coeff]
  split_ifs with hi
  · by_cases hx : x = 0
    · simp [hx]
    rw [order_single hx, hi, Nat.sub_sub_self he, hm]
    simp
  simp

end Term

private theorem derivative_monomial (j : ℤ) (x : R) :
    WittLift.derivation R (single j x) = single (j-1) ((j:R)*x) := by
  ext i
  rw [WittLift.derivation_coeff, coeff_single, coeff_single]
  by_cases h : i+1 = j
  · subst j
    simp
  rw [if_neg h, if_neg (by omega), mul_zero]

/-- The precise deformation term before imposing the weight equation. -/
theorem relativeD_spike_raw (n e l : ℕ) (x : R) (he : e ≤ n) :
    relativeD (spike n e l x) =
      single (-((3:ℤ)^e * (l:ℤ))-1) (-(l:R) * x^(3^e:ℕ)) := by
  let i : Fin (n+1) := ⟨n-e, by omega⟩
  rw [relativeD_eq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [spike_coeff, if_pos (show i.val = n-e from rfl), show n-i.val = e from
      Nat.sub_sub_self he, derivative_monomial, single_pow, single_mul_single]
    congr 1
    · rw [nsmul_eq_mul, Int.ofNat_sub (Nat.one_le_pow e 3 (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      congr 1
      ring
    rw [Int.cast_neg, Int.cast_natCast, mul_left_comm, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  intro j _ hj
  rw [spike_coeff, if_neg (fun heq => hj (Fin.ext heq)), map_zero, mul_zero]

/-- In the deformation the new differential has only the degree -m
term, one degree above the leading term of the original differential. -/
theorem relativeD_spike (n e l : ℕ) (x : R) (he : e ≤ n) (m : ℕ)
    (hm : m-1 = 3^e*l) (hl : 0 < l) :
    relativeD (spike n e l x) = single (-(m:ℤ)) (-(l:R) * x^(3^e:ℕ)) := by
  have hm' : 0 < m := by
    have hp : 0 < 3^e * l := by positivity
    omega
  have eq : (3:ℤ)^e * (l:ℤ) = (m:ℤ)-1 := by
    have hh := congrArg (fun y : ℕ => (y:ℤ)) hm.symm
    simpa [Int.ofNat_sub hm'] using hh
  rw [relativeD_spike_raw n e l x he, eq, show -((m:ℤ)-1)-1 = -(m:ℤ) by omega]

theorem relativeD_add_spike {n : ℕ} (a : TruncatedWittVector 3 (n+1) R⸨X⸩)
    (e l : ℕ) (x : R) (he : e ≤ n) (m : ℕ) (hm : m-1 = 3^e*l) (hl : 0 < l) :
    relativeD (a + spike n e l x) =
      relativeD a + single (-(m:ℤ)) (-(l:R) * x^(3^e:ℕ)) := by
  rw [relativeD_add, relativeD_spike n e l x he m hm hl]

end
end GL3LLC.WittPolar
