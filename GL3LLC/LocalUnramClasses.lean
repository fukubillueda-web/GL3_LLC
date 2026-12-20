import GL3LLC.LocalUnramMatrix
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Conjugacy and multiplicities in the finite character table

For regular residue the torus centralizer gives at most one coset for a
fixed torus element. The three distinct conjugates then give exactly the
three terms of the character. At level one we count scalar-unipotent
classes from the free entries of the two Jordan centralizers.
-/

namespace GL3LLC.LocalUnram

noncomputable section

open Finset
open scoped Classical

variable {G T : Type} [Group G] [Fintype G] [Fintype T]
  {P χ : G → ℂ} {p θ : T → ℂ} {E : Finset G} {R : Finset T}

def groupOrder (q m : ℕ) : ℂ :=
  ((q:ℂ)^3-1)*(((q:ℂ)^3-q)*((q:ℂ)^3-(q:ℂ)^2))*(q:ℂ)^(9*(m-1))

def torusOrder (q m : ℕ) : ℂ := ((q:ℂ)^3-1)*(q:ℂ)^(3*(m-1))

/-- Parameterize conjugates by left cosets of the centralizer. -/
structure Family (P : G → ℂ) (p : T → ℂ) (E : Finset G) (R : Finset T) where
  I : Type
  [fi : Fintype I]
  rep : I → G
  el : T → G
  mem : ∀ i, ∀ t ∈ R, rep i * el t * (rep i)⁻¹ ∈ E
  trace : ∀ t ∈ R, P (el t) = p t
  separates : ∀ t ∈ R, Function.Injective fun i => rep i * el t * (rep i)⁻¹

attribute [instance] Family.fi

namespace Family

variable (C : Family P p E R)

def contains (t : T) (g : G) : Prop := ∃ i, C.rep i * C.el t * (C.rep i)⁻¹ = g

def value (θ : T → ℂ) (g : G) : ℂ :=
  ∑ t ∈ R, if C.contains t g then θ t else 0

def chart (hinv : ∀ a x, P (a*x*a⁻¹) = P x) : Chart P p E R where
  I := C.I
  c := fun i t => C.rep i * C.el t * (C.rep i)⁻¹
  mem := C.mem
  phase := fun _ t ht => (hinv _ _).trans (C.trace t ht)

omit [Fintype G] [Fintype T] in
theorem value_eq (hinv : ∀ a x, P (a*x*a⁻¹) = P x) (θ : T → ℂ) (g : G) :
    C.value θ g = (C.chart hinv).value θ g := by
  unfold value Chart.value classFunction
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro t ht
  by_cases h : C.contains t g
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := h
    simp only [chart]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      exact if_neg (fun he => hj (C.separates t ht he))
    · simp
  · rw [if_neg h]
    exact (sum_eq_zero fun i _ => if_neg (fun he => h ⟨i,he⟩)).symm

end Family

/-- Local geometry of the regular locus: the cosets of the unramified
torus parameterize the conjugates. Its intersection with the class
consists of the three distinct Galois conjugates. -/
structure RegularTable (P χ : G → ℂ) (p θ : T → ℂ) (E : Finset G) (R : Finset T) where
  C : Family P p E R
  cosets : G ≃ C.I × T
  orbit : ∀ g ∈ E, ∃ t : Fin 3 → T,
    Function.Injective t ∧ (∀ i, t i ∈ R) ∧
    (∀ u ∈ R, C.contains u g ↔ u ∈ Set.range t) ∧ χ g = ∑ i, θ (t i)

variable {q r : ℕ}

theorem RegularTable.elliptic (D : RegularTable P χ p θ E R)
    (hinv : ∀ a x, P (a*x*a⁻¹) = P x)
    (hg : (Fintype.card G:ℂ) = groupOrder q r)
    (ht : (Fintype.card T:ℂ) = torusOrder q r) [Nonempty T] :
    Nonempty (Elliptic q r P χ p θ E R) := by
  refine ⟨⟨D.C.chart hinv,?_,?_⟩⟩
  · change (Fintype.card D.C.I:ℂ) = _
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card T:ℂ) ≠ 0)
    rw [← Nat.cast_mul, ← Fintype.card_prod, ← Fintype.card_congr D.cosets,
      hg, ht, groupOrder, torusOrder,
      show 9*(r-1) = 6*(r-1) + 3*(r-1) by omega, pow_add]
    ring
  intro g he
  obtain ⟨t,hinj,hm,ho,hχ⟩ := D.orbit g he
  rw [← D.C.value_eq hinv, Family.value, ← sum_filter, hχ]
  apply Finset.sum_bij (fun i _ => t i)
  · intro i _
    exact mem_filter.mpr ⟨hm i, (ho _ (hm i)).mpr ⟨i,rfl⟩⟩
  · exact fun i _ j _ h => hinj h
  · intro u hu
    obtain ⟨hr,hc⟩ := mem_filter.mp hu
    obtain ⟨i,rfl⟩ := (ho u hr).mp hc
    exact ⟨i,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

/-- Raw finite-field character table. The two product equivalences
express the coset decompositions using the free parameters of the
centralizers of the Jordan blocks. -/
structure FieldTable (k : Type) [Field k] (q : ℕ)
    (P χ : G → ℂ) (p θ : T → ℂ) (E : Finset G) (R : Finset T) where
  elliptic : RegularTable P χ p θ E R
  central : Family P p Eᶜ Rᶜ
  subregular : Family P p Eᶜ Rᶜ
  regular : Family P p Eᶜ Rᶜ
  center : central.I ≃ Unit
  jordan21 : G ≃ subregular.I × (k × k × k × kˣ × kˣ)
  jordan3 : G ≃ regular.I × (k × k × kˣ)
  character : ∀ g ∉ E, χ g =
    dimension q 1 * central.value θ g + (1-(q:ℂ)) * subregular.value θ g +
      regular.value θ g

omit [Group G] in
private theorem center_count {I A : Type} [Fintype I] [Finite A] [Nonempty A]
    (e : G ≃ I × A) (b : ℂ) (h : (Fintype.card G:ℂ) = b * Nat.card A) :
    (Fintype.card I:ℂ) = b := by
  letI := Fintype.ofFinite A
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card A:ℂ) ≠ 0)
  rw [← Nat.cast_mul, ← Fintype.card_prod, ← Fintype.card_congr e, h, Nat.card_eq_fintype_card]

theorem FieldTable.cuspidal {k : Type} [Field k] [Finite k]
    (D : FieldTable k q P χ p θ E R) (hq : Nat.card k = q)
    (hinv : ∀ a x, P (a*x*a⁻¹) = P x)
    (hg : (Fintype.card G:ℂ) = groupOrder q 1)
    (ht : (Fintype.card T:ℂ) = torusOrder q 1) [Nonempty T] :
    Nonempty (Cuspidal q P χ p θ E R) := by
  obtain ⟨A⟩ := D.elliptic.elliptic hinv hg ht
  have hpos : 1 ≤ q := hq ▸ Nat.card_pos
  refine ⟨⟨A, D.central.chart hinv, D.subregular.chart hinv, D.regular.chart hinv,
    ?_, ?_, ?_, ?_⟩⟩
  · exact (Fintype.card_congr D.center).trans Fintype.card_unit
  · apply center_count D.jordan21
    simp only [hg, groupOrder, Nat.card_prod, Nat.card_units, hq,
      Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    norm_num
    ring
  · apply center_count D.jordan3
    simp only [hg, groupOrder, Nat.card_prod, Nat.card_units, hq,
      Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    norm_num
    ring
  · intro g he
    rw [D.character g he, D.central.value_eq hinv,
      D.subregular.value_eq hinv, D.regular.value_eq hinv]

end
end GL3LLC.LocalUnram
