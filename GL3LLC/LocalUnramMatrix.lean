import GL3LLC.LocalUnramTransverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Finite matrix Gauss sums in degree three

The input formulas below are pointwise character formulas and finite
parametrizations. The passage to sums, including vanishing by orthogonality,
is independent of any local functional equation. Both traces are taken on
inverse elements and include the inverse determinant or norm twist.
-/

namespace GL3LLC.LocalUnram

noncomputable section
open Finset
open scoped Classical

variable {G T : Type} [Group G] [Group T] [Fintype G] [Fintype T]

private theorem character_zero {A : Type} [Group A] [Fintype A]
    (χ : A →* ℂ) (hn : χ ≠ 1) : ∑ u, χ u = 0 := by
  by_contra h
  apply hn
  ext a
  change χ a = 1
  apply mul_right_cancel₀ h
  rw [one_mul, mul_sum]
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft a) _

/-- Decomposition of the restriction to the last congruence subgroup.
The coefficients are diagonal blocks of the operator on the isotypic
spaces. In the inflated case the only character comes from the twist. -/
structure Spectrum (G : Type) [Group G] (χ : G → ℂ) where
  A : Type
  [groupA : Group A]
  [finiteA : Fintype A]
  shift : A → G
  I : Type
  [finiteI : Fintype I]
  b : I → A →* ℂ
  coeff : G → I → ℂ
  expand : ∀ g u, χ (g * shift u) = ∑ i, coeff g i * b i u
  nontrivial : ∀ i, b i ≠ 1

attribute [instance] Spectrum.groupA Spectrum.finiteA Spectrum.finiteI

/-- The Fourier coefficient of a matrix on the last layer is its residue.
Only the residues opposite to a spectral coefficient can occur. -/
structure Support {χ : G → ℂ} (H : Spectrum G χ) (P : G → ℂ) (E : Finset G) where
  freq : G → H.A →* ℂ
  phase : ∀ g u, P (g * H.shift u) = P g * freq g u
  stable : ∀ g u, g * H.shift u ∈ E ↔ g ∈ E
  match_mem : ∀ g i, freq g * H.b i = 1 → g ∈ E

namespace Spectrum
variable {χ : G → ℂ} (H : Spectrum G χ)

theorem restrict (P : G → ℂ) (E : Finset G) (D : Support H P E) :
    (∑ g, P g * χ g) = ∑ g ∈ E, P g * χ g := by
  have hc (g : G) (hg : g ∉ E) :
      ∑ u, P (g * H.shift u) * χ (g * H.shift u) = 0 := by
    simp_rw [D.phase, H.expand, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    calc
      _ = (P g * H.coeff g i) * ∑ u, (D.freq g * H.b i) u := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by rw [MonoidHom.mul_apply]; ring
      _ = 0 := by rw [character_zero _ (fun h => hg (D.match_mem g i h)), mul_zero]
  rw [← sum_add_sum_compl E (fun g => P g * χ g)]
  suffices h : ∑ g ∈ Eᶜ, P g * χ g = 0 by rw [h, add_zero]
  have hcard : (Fintype.card H.A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  rw [mul_zero, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  calc
    _ = ∑ u, ∑ g ∈ Eᶜ, P (g * H.shift u) * χ (g * H.shift u) := by
      apply sum_congr rfl
      intro u _
      symm
      refine sum_bij' (fun g _ => g * H.shift u) (fun g _ => g * (H.shift u)⁻¹)
        ?_ ?_ (fun g _ => mul_inv_cancel_right _ _) (fun g _ => inv_mul_cancel_right _ _)
        (fun _ _ => rfl)
      · simpa only [mem_compl, D.stable] using fun (g : G) (h : g ∉ E) => h
      · intro g hg
        rw [mem_compl, ← D.stable _ u, inv_mul_cancel_right]
        exact mem_compl.mp hg
    _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun g hg => hc g (mem_compl.mp hg)

/-- Higher shells see the trivial frequency on the last layer. -/
theorem inner_zero (P : G → ℂ) (hp : ∀ g u, P (g * H.shift u) = P g) :
    ∑ g, P g * χ g = 0 := by
  let D : Support H P ∅ := {
    freq := fun _ => 1
    phase := fun g u => by rw [hp, MonoidHom.one_apply, mul_one]
    stable := fun g u => by simp
    match_mem := fun _ i hi => (H.nontrivial i (by simpa using hi)).elim }
  rw [H.restrict P ∅ D, sum_empty]

end Spectrum

/-- The level-one substitute for the last layer. If the finite dual
has no fixed vector, summing its operators gives the zero operator. -/
theorem noFixed_sum {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ v : Matrix (Fin n) (Fin n) ℂ, (∀ g, ρ g * v = v) → v = 0) :
    ∑ g, Matrix.trace (ρ g) = 0 := by
  have hv : ∑ g, ρ g = 0 := by
    apply h
    intro g
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) _
  rw [← Matrix.trace_sum, hv, Matrix.trace_zero]

section Charts

variable {I : Type} {P χ : G → ℂ} {p θ : T → ℂ} {E : Finset G} {R : Finset T}
  {q r M : ℕ}

/-- Multiplicity of each point of a conjugacy parametrization, weighted
by its character value. No injectivity is required. -/
def classFunction (C : Finset I) (R : Finset T) (c : I → T → G)
    (w : I → T → ℂ) (g : G) : ℂ :=
  ∑ i ∈ C, ∑ t ∈ R, if c i t = g then w i t else 0

omit [Group G] [Group T] [Fintype G] [Fintype T] in
theorem class_sum (C : Finset I) (c : I → T → G) (w : I → T → ℂ)
    (hc : ∀ i ∈ C, ∀ t ∈ R, c i t ∈ E)
    (hp : ∀ i ∈ C, ∀ t ∈ R, P (c i t) = p t) :
    (∑ g ∈ E, P g * classFunction C R c w g) =
      ∑ i ∈ C, ∑ t ∈ R, p t * w i t := by
  simp only [classFunction, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp [mul_ite, hc i hi t ht, hp i hi t ht]

/-- Conjugacy classes with a fixed value along the first index. -/
structure Chart (P : G → ℂ) (p : T → ℂ) (E : Finset G) (R : Finset T) where
  I : Type
  [fi : Fintype I]
  c : I → T → G
  mem : ∀ i, ∀ t ∈ R, c i t ∈ E
  phase : ∀ i, ∀ t ∈ R, P (c i t) = p t

attribute [instance] Chart.fi

namespace Chart

def value (C : Chart P p E R) (θ : T → ℂ) :=
  classFunction univ R C.c (fun _ => θ)

omit [Group G] [Group T] [Fintype G] [Fintype T] in
theorem total (C : Chart P p E R) (θ : T → ℂ) :
    (∑ g ∈ E, P g * C.value θ g) =
      (Fintype.card C.I : ℂ) * ∑ t ∈ R, p t * θ t := by
  rw [value, class_sum (p := p) _ _ _ (fun i _ => C.mem i) (fun i _ => C.phase i),
    sum_const, card_univ, nsmul_eq_mul]

end Chart

def dimension (q r : ℕ) : ℂ := ((q:ℂ)-1) * ((q:ℂ)^2-1) * (q:ℂ)^(3*(r-1))

/-- On a regular elliptic conjugacy class the intersection with the torus
is the three Galois conjugates. Indexing by G/T and t thus gives precisely
the three terms of the character formula. -/
structure Elliptic (q r : ℕ) (P χ : G → ℂ) (p θ : T → ℂ)
    (E : Finset G) (R : Finset T) where
  C : Chart P p E R
  index : (Fintype.card C.I : ℂ) =
    ((q:ℂ)^3-q) * ((q:ℂ)^3-(q:ℂ)^2) * (q:ℂ)^(6*(r-1))
  character : ∀ g ∈ E, χ g = C.value θ g

omit [Group G] [Group T] [Fintype G] [Fintype T] in
theorem Elliptic.total (D : Elliptic q r P χ p θ E R) (hr : 0 < r) :
    (∑ g ∈ E, P g * χ g) =
      dimension q r * (q:ℂ)^(3*r) * ∑ t ∈ R, p t * θ t := by
  have hc : (Fintype.card D.C.I : ℂ) = dimension q r * (q:ℂ)^(3*r) := by
    rw [D.index, dimension, show 3*r = 3 + 3*(r-1) by omega,
      show 6*(r-1) = 3*(r-1) + 3*(r-1) by omega, pow_add, pow_add]
    ring
  rw [← hc, ← D.C.total θ]
  exact sum_congr rfl fun g hg => by rw [D.character g hg]

/-- Level one. The three scalar-unipotent charts are indexed by partitions
(1,1,1), (2,1), (3). Off these and the elliptic classes the trace is zero. -/
structure Cuspidal (q : ℕ) (P χ : G → ℂ) (p θ : T → ℂ)
    (E : Finset G) (R : Finset T) where
  elliptic : Elliptic q 1 P χ p θ E R
  central : Chart P p Eᶜ Rᶜ
  subregular : Chart P p Eᶜ Rᶜ
  regular : Chart P p Eᶜ Rᶜ
  cardinal₁ : Fintype.card central.I = 1
  cardinal₂ : (Fintype.card subregular.I : ℂ) = ((q:ℂ)+1)*((q:ℂ)^3-1)
  cardinal₃ : (Fintype.card regular.I : ℂ) = (q:ℂ)*((q:ℂ)^2-1)*((q:ℂ)^3-1)
  character : ∀ g ∉ E, χ g =
    dimension q 1 * central.value θ g + (1-(q:ℂ)) * subregular.value θ g +
      regular.value θ g

omit [Group G] [Group T] in
theorem Cuspidal.total (D : Cuspidal q P χ p θ E R) :
    (∑ g, P g * χ g) =
      dimension q 1 * (q:ℂ)^(3*1) * ∑ t, p t * θ t := by
  have h : (∑ g ∈ Eᶜ, P g * χ g) =
      dimension q 1 * (q:ℂ)^(3*1) * ∑ t ∈ Rᶜ, p t * θ t := by
    calc
      _ = ∑ g ∈ Eᶜ, (dimension q 1 * (P g * D.central.value θ g) +
          (1-(q:ℂ)) * (P g * D.subregular.value θ g) + P g * D.regular.value θ g) := by
        apply sum_congr rfl
        intro g hg
        rw [D.character g (mem_compl.mp hg)]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
          D.central.total, D.subregular.total, D.regular.total,
          D.cardinal₁, D.cardinal₂, D.cardinal₃, dimension]
        norm_num
        ring
  rw [← sum_add_sum_compl E (fun g => P g * χ g),
    ← sum_add_sum_compl R (fun t => p t * θ t), D.elliptic.total (by decide), h, mul_add]

end Charts

section Scalar

variable {P χ : G → ℂ} {p θ : T → ℂ} {E : Finset G} {R : Finset T}
  {q r M : ℕ}

/-- When r=1 the entire inflated finite group replaces the inducing
subgroup, and both transverse depths are one. -/
def lower (r : ℕ) := max 1 (r/2)
def upper (r : ℕ) := (r+1)/2

/-- Pointwise character data on scalar residue. The index I is G/H, with H
the inducing subgroup. The scalar-residue part of H is parametrized by the
torus and two off-diagonal integral coordinates. When r=1, I is a singleton. -/
structure Scalar (q r M : ℕ) (P χ : G → ℂ) (p θ : T → ℂ)
    (E : Finset G) (R : Finset T) where
  I : Type
  [fi : Fintype I]
  H : Type
  B : Finset H
  conj : I → H → G
  mem : ∀ i, ∀ u ∈ B, conj i u ∈ E
  phase : H → ℂ
  invariant : ∀ i, ∀ u ∈ B, P (conj i u) = phase u
  τ : H → ℂ
  dim : ℂ
  index : dimension q r = (Fintype.card I : ℂ) * dim
  induce : ∀ g ∈ E, χ g = classFunction univ B conj (fun _ => τ) g
  S : Type
  [ringS : CommRing S]
  [finiteS : Fintype S]
  J : Jet S q M
  ν : S →* ℂ
  primitive : J.Primitive ν
  decomp : T × S × S → H
  covers : Set.BijOn decomp ↑(R ×ˢ (J.ball (lower r) ×ˢ J.ball (lower r))) ↑B
  trace : ∀ t ∈ R, ∀ x ∈ J.ball (lower r), ∀ y ∈ J.ball (lower r),
    phase (decomp (t,x,y)) = p t
  character : ∀ t ∈ R, ∀ x ∈ J.ball (lower r), ∀ y ∈ J.ball (lower r),
    τ (decomp (t,x,y)) =
      if upper r ≤ J.v x ∧ upper r ≤ J.v y then dim * θ t * ν (J.det x y) else 0

attribute [instance] Scalar.fi Scalar.ringS Scalar.finiteS

namespace Scalar

variable (D : Scalar q r M P χ p θ E R)

omit [Group G] [Group T] [Fintype G] [Fintype T] in
private theorem torus_row (hr : 0 < r) (hm : r < M) (t : T) (ht : t ∈ R) :
    (∑ x ∈ D.J.ball (lower r), ∑ y ∈ D.J.ball (lower r),
      D.phase (D.decomp (t,x,y)) * D.τ (D.decomp (t,x,y))) =
    p t * (D.dim * θ t) * (q:ℂ)^(3*M) := by
  have hu : 1 ≤ upper r := by unfold upper; omega
  have hm' : 2 * upper r ≤ M := by unfold upper; omega
  have sub : D.J.ball (upper r) ⊆ D.J.ball (lower r) := by
    intro x hx
    rw [D.J.mem_ball] at hx ⊢
    unfold upper at hx
    unfold lower
    omega
  rw [← D.J.transverse_sum D.ν D.primitive _ hu hm']
  calc
    _ = ∑ x ∈ D.J.ball (upper r), ∑ y ∈ D.J.ball (upper r),
        D.phase (D.decomp (t,x,y)) * D.τ (D.decomp (t,x,y)) := by
      symm
      rw [← sum_product' (f := fun x y =>
        D.phase (D.decomp (t,x,y)) * D.τ (D.decomp (t,x,y))),
        ← sum_product' (f := fun x y =>
        D.phase (D.decomp (t,x,y)) * D.τ (D.decomp (t,x,y)))]
      apply sum_subset (Finset.product_subset_product sub sub)
      rintro ⟨x,y⟩ hx hy
      rw [mem_product] at hx hy
      rw [D.character t ht x hx.1 y hx.2, if_neg (by simpa only [D.J.mem_ball] using hy),
        mul_zero]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [D.trace t ht x (sub hx) y (sub hy), D.character t ht x (sub hx) y (sub hy),
        if_pos ⟨(D.J.mem_ball _ _).mp hx,(D.J.mem_ball _ _).mp hy⟩]
      simp only [mul_assoc]

include D in
omit [Group G] [Group T] [Fintype G] [Fintype T] in
theorem total (hr : 0 < r) (hm : r < M) :
    (∑ g ∈ E, P g * χ g) =
      dimension q r * (q:ℂ)^(3*M) * ∑ t ∈ R, p t * θ t := by
  have he : (∑ u ∈ D.B, D.phase u * D.τ u) =
      ∑ t ∈ R, p t * (D.dim * θ t) * (q:ℂ)^(3*M) := by
    let B := D.J.ball (lower r)
    calc
      _ = ∑ z ∈ R ×ˢ (B ×ˢ B), D.phase (D.decomp z) * D.τ (D.decomp z) := by
        symm
        exact sum_bij' (fun z _ => D.decomp z) (fun u hu =>
          (D.covers.2.2 hu).choose) (fun z hz => D.covers.1 hz)
          (fun u hu => (D.covers.2.2 hu).choose_spec.1)
          (fun z hz => D.covers.2.1 (D.covers.2.2 (D.covers.1 hz)).choose_spec.1 hz
            (D.covers.2.2 (D.covers.1 hz)).choose_spec.2)
          (fun u hu => (D.covers.2.2 hu).choose_spec.2)
          (fun _ _ => rfl)
      _ = _ := by
        rw [sum_product]
        apply sum_congr rfl
        intro t ht
        rw [sum_product]
        exact D.torus_row hr hm t ht
  calc
    _ = ∑ g ∈ E, P g * classFunction univ D.B D.conj (fun _ => D.τ) g :=
      sum_congr rfl fun g hg => by rw [D.induce g hg]
    _ = _ := by
      rw [class_sum (p := D.phase) _ _ _ (fun i _ => D.mem i) (fun i _ => D.invariant i),
        sum_const, card_univ, nsmul_eq_mul, he, D.index, mul_sum, mul_sum]
      exact sum_congr rfl fun t _ => by ring

end Scalar
end Scalar

/-- Last-layer data for positive-depth Fourier averaging on both sides. -/
structure Layers (P : ℕ → G → ℂ) (χ : G → ℂ) (p θ : T → ℂ)
    (E : Finset G) (R : Finset T) where
  matrix : Spectrum G χ
  torus : Spectrum T θ
  matrix_support : Support matrix (P 0) E
  torus_support : Support torus p R
  inner : ∀ n, 0 < n → ∀ g u, P n (g * matrix.shift u) = P n g

/-- Level-one cuspidality and the two possible types of last-layer spectrum.
P n is the matrix Fourier phase on the shell n steps inside the outer one. -/
inductive FiniteType (q r M : ℕ) (P : ℕ → G → ℂ) (χ : G → ℂ) (p θ : T → ℂ) : Type 1
  | tame {E R n} (hr : r = 1) (hm : M = 1)
      (D : Cuspidal q (P 0) χ p θ E R) (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
      (ht : ∀ g, χ g = Matrix.trace (ρ g))
      (hn : ∀ v, (∀ g, ρ g * v = v) → v = 0)
      (hp : ∀ k, 0 < k → ∀ g, P k g = 1)
  | elliptic {E R} (hr : 1 < r) (hm : M = r) (L : Layers P χ p θ E R)
      (D : Elliptic q r (P 0) χ p θ E R)
  | scalar {E R} (hr : 0 < r) (hm : r < M) (L : Layers P χ p θ E R)
      (D : Scalar q r M (P 0) χ p θ E R)

namespace FiniteType

variable {q r M : ℕ} {P : ℕ → G → ℂ} {χ : G → ℂ} {p θ : T → ℂ}

/-- The complete finite matrix sum, before division by D. -/
theorem matrix_gauss (H : FiniteType q r M P χ p θ) :
    (∑ g, P 0 g * χ g) = dimension q r * (q:ℂ)^(3*M) * ∑ t, p t * θ t := by
  cases H with
  | tame hr hm D _ _ _ _ =>
    rw [hr, hm]
    exact D.total
  | elliptic hr hm L D =>
    rw [L.matrix.restrict _ _ L.matrix_support, L.torus.restrict _ _ L.torus_support, hm]
    exact D.total (by omega)
  | scalar hr hm L D =>
    rw [L.matrix.restrict _ _ L.matrix_support, L.torus.restrict _ _ L.torus_support]
    exact D.total hr hm

/-- Vanishing of the shells strictly inside the Fourier support. -/
theorem inner_zero (H : FiniteType q r M P χ p θ) (n : ℕ) (hn : 0 < n) :
    ∑ g, P n g * χ g = 0 := by
  cases H with
  | tame _ _ _ ρ ht h hp =>
    simp_rw [hp n hn, one_mul, ht]
    exact noFixed_sum ρ h
  | elliptic _ _ L _ => exact L.matrix.inner_zero _ (L.inner n hn)
  | scalar _ _ L _ => exact L.matrix.inner_zero _ (L.inner n hn)

end FiniteType
end
end GL3LLC.LocalUnram
