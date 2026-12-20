import GL3LLC.LocalUnramClasses
import GL3LLC.LocalUnramInduction
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Highest congruence characters

The classical type restrictions below are expressed before averaging.
Their labels are residues in M₃(k) and in the cubic field. The twist adds
the same scalar to these labels. In degree three a matrix without a base
eigenvalue is regular elliptic. Translation by a scalar cannot change this
condition, even if the characteristic is three.
-/

namespace GL3LLC.LocalUnram

noncomputable section
open scoped Classical Matrix
open Finset

variable {G T : Type} [Group G] [Group T] [Fintype G] [Fintype T]

/-- The trace pairing identifies labels with characters injectively. The
labels b of the untwisted type are shifted by d under the determinant twist. -/
structure Last (V : Type) [AddCommGroup V] (G : Type) [Group G]
    (P χ : G → ℂ) (d : V) where
  A : Type
  [groupA : Group A]
  [finiteA : Fintype A]
  shift : A → G
  res : G → V
  stable : ∀ g u, res (g * shift u) = res g
  pair : V → A →* ℂˣ
  additive : ∀ a b, pair (a+b) = pair a * pair b
  perfect : Function.Injective pair
  trivial : pair 0 = 1
  phase : ∀ g u, P (g * shift u) = P g * (pair (res g) u:ℂ)
  I : Type
  [finiteI : Fintype I]
  b : I → V
  coeff : G → I → ℂ
  expand : ∀ g u, χ (g * shift u) =
    (pair d u:ℂ)⁻¹ * ∑ i, coeff g i * (pair (b i) u:ℂ)⁻¹

attribute [instance] Last.groupA Last.finiteA Last.finiteI

namespace Last

variable {V : Type} [AddCommGroup V] {P χ : G → ℂ} {d : V} (D : Last V G P χ d)

def spectrum (hn : ∀ i, D.b i + d ≠ 0) : Spectrum G χ where
  A := D.A
  shift := D.shift
  I := D.I
  b := fun i => (Units.coeHom ℂ).comp (D.pair (D.b i + d))⁻¹
  coeff := D.coeff
  expand := fun g u => by
    simp only [D.expand, MonoidHom.comp_apply, MonoidHom.inv_apply, Units.coeHom_apply,
      Units.val_inv_eq_inv_val, D.additive, MonoidHom.mul_apply, Units.val_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_inv_rev]; ring
  nontrivial := by
    intro i hi
    apply hn i
    apply D.perfect
    rw [D.trivial]
    ext u
    have h := DFunLike.congr_fun hi u
    simpa using h

def selected (good : V → Prop) : Finset G := univ.filter fun g => good (D.res g)

def support (hn : ∀ i, D.b i + d ≠ 0) (good : V → Prop)
    (hg : ∀ i, good (D.b i + d)) :
    Support (D.spectrum hn) P (D.selected good) where
  freq := fun g => (Units.coeHom ℂ).comp (D.pair (D.res g))
  phase := D.phase
  stable := fun g u => by simp only [spectrum, selected, mem_filter, mem_univ, D.stable]
  match_mem := by
    intro g i h
    have he : D.res g = D.b i + d := by
      apply D.perfect
      ext u
      have hu := DFunLike.congr_fun h u
      change (D.pair (D.res g) u:ℂ) * ((D.pair (D.b i + d) u)⁻¹:ℂˣ).val = 1 at hu
      rw [Units.val_inv_eq_inv_val, ← div_eq_mul_inv] at hu
      exact (div_eq_one_iff_eq (D.pair (D.b i + d) u).ne_zero).mp hu
    simp only [selected, mem_filter, mem_univ, true_and, he]
    exact hg i

end Last

variable (k l : Type) [Field k] [Field l] [Algebra k l]

abbrev Matrix3 (k : Type) := Matrix (Fin 3) (Fin 3) k

def irreducibleResidue (B : Matrix3 k) : Prop :=
  ∀ (v : Fin 3 → k) (a : k), B *ᵥ v = a • v → v = 0

theorem irreducible_translate {B : Matrix3 k} (hb : irreducibleResidue k B) (c : k) :
    irreducibleResidue k (B + c • (1 : Matrix3 k)) := by
  intro v a hv
  apply hb v (a-c)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  rw [sub_smul, eq_sub_iff_add_eq]
  exact hv

theorem irreducible_nonzero {B : Matrix3 k} (hb : irreducibleResidue k B) : B ≠ 0 := by
  intro h
  subst B
  have hv := hb (fun _ => 1) 0 (by simp)
  exact one_ne_zero (congrFun hv 0)

def nonscalarResidue (x : l) : Prop := ∀ a : k, x ≠ algebraMap k l a

theorem nonscalar_translate {x : l} (hx : nonscalarResidue k l x) (c : k) :
    nonscalarResidue k l (x + algebraMap k l c) := by
  intro a h
  exact hx (a-c) (by rw [map_sub, eq_sub_iff_add_eq]; exact h)

variable {q r M : ℕ} {P : ℕ → G → ℂ} {χ : G → ℂ} {p θ : T → ℂ}


/-- The restrictions involve the *untwisted* regular orbit. The relation
S says that the two traces agree modulo the penultimate ideal. -/
structure RegularOrbit (P χ : G → ℂ) (p θ : T → ℂ) (S : G → G → Prop) where
  c : k
  g : Last (Matrix3 k) G P χ (c • (1 : Matrix3 k))
  t : Last l T p θ (algebraMap k l c)
  matrix : ∀ i, irreducibleResidue k (g.b i)
  torus : ∀ i, nonscalarResidue k l (t.b i)
  congruent : ∀ x u, S x (x * g.shift u)
  table : RegularTable P χ p θ
    (g.selected (irreducibleResidue k)) (t.selected (nonscalarResidue k l))

/-- In the inflated case the untwisted type has only the zero label. -/
structure InflatedOrbit (q r M : ℕ) (P χ : G → ℂ) (p θ : T → ℂ)
    (S : G → G → Prop) {U : Type} (W : Window q M U) where
  c : kˣ
  g : Last (Matrix3 k) G P χ ((c:k) • (1 : Matrix3 k))
  t : Last l T p θ (algebraMap k l (c : k))
  matrix : ∀ i, g.b i = 0
  torus : ∀ i, t.b i = 0
  congruent : ∀ x u, S x (x * g.shift u)
  table : InducingTable q r M P χ p θ
    (g.selected (· = (c:k) • (1 : Matrix3 k))) (t.selected (· = algebraMap k l (c:k))) W

variable {S : G → G → Prop}

theorem RegularOrbit.finiteType (D : RegularOrbit k l (P 0) χ p θ S)
    (hr : 1 < r) (hm : M = r) (hinv : ∀ a x, P 0 (a*x*a⁻¹) = P 0 x)
    (hinner : ∀ n, 0 < n → ∀ a b, S a b → P n b = P n a)
    (hgc : (Fintype.card G:ℂ) = groupOrder q r)
    (htc : (Fintype.card T:ℂ) = torusOrder q r) :
    Nonempty (FiniteType q r M P χ p θ) := by
  have hg i := irreducible_translate k (D.matrix i) D.c
  have ht i := nonscalar_translate k l (D.torus i) D.c
  have hn i := irreducible_nonzero k (hg i)
  have hu i : D.t.b i + algebraMap k l D.c ≠ 0 := by simpa using ht i 0
  obtain ⟨A⟩ := D.table.elliptic hinv hgc htc
  refine ⟨.elliptic hr hm ?_ A⟩
  exact ⟨D.g.spectrum hn, D.t.spectrum hu, D.g.support hn _ hg, D.t.support hu _ ht,
    fun n h x u => hinner n h _ _ (D.congruent x u)⟩

theorem InflatedOrbit.finiteType {U : Type} {W : Window q M U}
    (D : InflatedOrbit k l q r M (P 0) χ p θ S W) (hr : 0 < r)
    (hm : r < M) (hinv : ∀ a x, P 0 (a*x*a⁻¹) = P 0 x)
    (hinner : ∀ n, 0 < n → ∀ a b, S a b → P n b = P n a)
    (hd : χ 1 = dimension q r) (hν : ∃ u, W.ν (W.base u) ≠ 1) :
    Nonempty (FiniteType q r M P χ p θ) := by
  have hg i : D.g.b i + (D.c:k) • (1:Matrix3 k) = (D.c:k) • (1:Matrix3 k) := by
    rw [D.matrix, zero_add]
  have ht i : D.t.b i + algebraMap k l (D.c:k) = algebraMap k l (D.c:k) := by
    rw [D.torus, zero_add]
  have hn i : D.g.b i + (D.c:k) • (1:Matrix3 k) ≠ 0 := by
    rw [hg]
    exact smul_ne_zero D.c.ne_zero one_ne_zero
  have hu i : D.t.b i + algebraMap k l (D.c:k) ≠ 0 := by
    rw [ht]
    exact (map_ne_zero (algebraMap k l)).mpr D.c.ne_zero
  refine ⟨.scalar hr hm ?_ (D.table.scalar hinv hd hν)⟩
  exact ⟨D.g.spectrum hn, D.t.spectrum hu, D.g.support hn _ hg, D.t.support hu _ ht,
    fun n h x u => hinner n h _ _ (D.congruent x u)⟩

end
end GL3LLC.LocalUnram
