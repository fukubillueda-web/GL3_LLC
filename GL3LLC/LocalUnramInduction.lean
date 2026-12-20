import GL3LLC.LocalUnramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Scalar-residue coordinates and induced characters

We keep the Heisenberg character and the determinant twist separate.
Splitting the skew group algebra gives a diagonal torus and two
off-diagonal strings. Their traces, determinants and uniqueness, the
induction degree, and restriction to the scalar locus are proved here.
-/

namespace GL3LLC.LocalUnram

noncomputable section

open Finset
open scoped Classical

namespace Jet

variable {S : Type} [CommRing S] [Fintype S] {q M : ℕ} (J : Jet S q M)

def diagonal (t : S) : Matrix (Fin 3) (Fin 3) S :=
  !![t,0,0; 0,J.σ t,0; 0,0,J.σ (J.σ t)]

def off (x y : S) : Matrix (Fin 3) (Fin 3) S :=
  !![1, x, J.σ (J.σ y); y, 1, J.σ x; J.σ (J.σ x), J.σ y, 1]

theorem trace_off (t x y : S) :
    (J.diagonal t * J.off x y).trace = (J.diagonal t).trace := by
  simp [diagonal, off, Matrix.trace, Fin.sum_univ_succ]

theorem det_off (t x y : S) :
    (J.diagonal t * J.off x y).det = (J.diagonal t).det * J.det x y := by
  rw [Matrix.det_mul, off, J.split_det]

theorem coordinates {t u : Sˣ} {x y a b : S}
    (h : J.diagonal t * J.off x y = J.diagonal u * J.off a b) :
    t = u ∧ x = a ∧ y = b := by
  have he (i j : Fin 3) := congrArg (fun v : Matrix (Fin 3) (Fin 3) S => v i j) h
  have ht := he 0 0
  have hx := he 0 1
  have hy := he 0 2
  simp [diagonal, off, Matrix.mul_apply, Fin.sum_univ_succ] at ht hx hy
  have htu : t = u := Units.ext ht
  subst u
  exact ⟨rfl, t.isUnit.mul_left_cancel hx,
    J.σ.injective (J.σ.injective (t.isUnit.mul_left_cancel hy))⟩

theorem trace_diagonal (t : S) : (J.diagonal t).trace = J.tr t := by
  simp [diagonal, Matrix.trace, Fin.sum_univ_succ, tr, add_assoc]

theorem det_diagonal (t : S) : (J.diagonal t).det = J.nm t := by
  simp [diagonal, Matrix.det_fin_three, nm]

theorem trace_orthogonal (t x y : S) :
    (J.diagonal t * (J.off x y - 1)).trace = 0 := by
  rw [mul_sub, mul_one, Matrix.trace_sub, J.trace_off, sub_self]

/-- A single trace-one element suffices to lift every element of
the last base ideal, even in residue characteristic three. -/
theorem trace_lift (w : S) (hw : J.tr w = 1) (a : S) (ha : J.σ a = a)
    (hv : M ≤ J.v (1-a)+1) : ∃ z, M ≤ J.v z + 1 ∧ J.tr z = 1-a := by
  refine ⟨(1-a)*w,?_,?_⟩
  · have := J.vmul (1-a) w
    omega
  · calc
      _ = (1-a) * J.tr w := by simp only [tr, map_sub, map_one, map_mul, ha, mul_add]
      _ = _ := by rw [hw, mul_one]

end Jet

variable {G T : Type} [Group G]
  {P χ : G → ℂ} {p θ : T → ℂ} {E : Finset G} {R : Finset T}
  {q r M : ℕ} {U : Type}

/-- The filtered cubic ring with the image of the last base layer.
The concrete instance is constructed from local-field data in
`LocalUnramDVR`. -/
structure Window (q M : ℕ) (U : Type) where
  S : Type
  [ringS : CommRing S]
  [finiteS : Fintype S]
  J : Jet S q M
  ν : S →* ℂ
  base : U → S
  base_fixed : ∀ u, J.σ (base u) = base u
  base_depth : ∀ u, M ≤ J.v (1-base u) + 1
  trace_one : ∃ w, J.tr w = 1

attribute [instance] Window.ringS Window.finiteS

/-- Scalar chart before multiplying out the determinant twist. The
top-layer elements of the base are U and W.ν extends the inverse twist.
The trace-one element encodes the perfect integral trace pairing. -/
structure InducingTable (q r M : ℕ) (P χ : G → ℂ) (p θ : T → ℂ)
    (E : Finset G) (R : Finset T) {U : Type} (W : Window q M U) where
  I : Type
  [fi : Fintype I]
  H : Type
  [groupH : Group H]
  [finiteH : Fintype H]
  embed : H →* G
  injective : Function.Injective embed
  rep : I → G
  B : Finset H
  mem : ∀ i h, rep i * embed h * (rep i)⁻¹ ∈ E ↔ h ∈ B
  split : H →* Matrix (Fin 3) (Fin 3) W.S
  torus : T → W.Sˣ
  torus_injective : Function.Injective torus
  decomp : T × W.S × W.S → H
  in_scalar : ∀ t ∈ R, ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r),
    decomp (t,x,y) ∈ B
  spans : ∀ h ∈ B, ∃ t ∈ R, ∃ x ∈ W.J.ball (lower r), ∃ y ∈ W.J.ball (lower r), decomp (t,x,y) = h
  mult : T → H
  transverse : W.S → W.S → H
  product : ∀ t ∈ R, ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r),
    decomp (t,x,y) = mult t * transverse x y
  diagonal : ∀ t ∈ R, split (mult t) = W.J.diagonal (torus t)
  off : ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r),
    split (transverse x y) = W.J.off x y
  ψ : W.S → ℂ
  phase : ∀ h, P (embed h) = ψ (split h).trace
  phase_t : ∀ t, p t = ψ (W.J.tr (torus t))
  θ₀ : T → ℂ
  norm_twist : ∀ t, θ t = θ₀ t * W.ν (W.J.nm (torus t))
  τ : H → ℂ
  -- The restriction of the Heisenberg character to central units
  -- times the principal-unit subgroup (AOPS10, Lemma 5.5).
  shallow : Subgroup H
  deep : Subgroup H
  nested : deep ≤ shallow
  on_torus : ∀ t ∈ R, mult t ∈ deep
  on_transverse : ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r),
    transverse x y ∈ shallow
  deep_iff : ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r),
    transverse x y ∈ deep ↔ upper r ≤ W.J.v x ∧ upper r ≤ W.J.v y
  η : H → ℂ
  restriction : ∀ h ∈ shallow, τ h = if h ∈ deep then τ 1 * η h else 0
  multiplicative : ∀ a ∈ deep, ∀ b ∈ deep, η (a*b) = η a * η b
  torus_value : ∀ t ∈ R, η (mult t) = θ₀ t
  β : W.S
  additive : W.S → ℂ
  trivial : additive 0 = 1
  linear : ∀ x ∈ W.J.ball (lower r), ∀ y ∈ W.J.ball (lower r), transverse x y ∈ deep →
    η (transverse x y) =
      additive (W.J.diagonal β * (split (transverse x y)-1)).trace
  induction : ∀ g, χ g = classFunction univ univ
    (fun i h => rep i * embed h * (rep i)⁻¹) (fun _ h => τ h * W.ν (split h).det) g

attribute [instance] InducingTable.fi InducingTable.groupH InducingTable.finiteH

namespace InducingTable

variable {W : Window q M U} (D : InducingTable q r M P χ p θ E R W)

def element (i : D.I) (h : D.H) := D.rep i * D.embed h * (D.rep i)⁻¹

def value (h : D.H) := D.τ h * W.ν (D.split h).det

private theorem primitive (hn : ∃ u, W.ν (W.base u) ≠ 1) : W.J.Primitive W.ν := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨w,hw⟩ := W.trace_one
  obtain ⟨z,hz,ht⟩ := W.J.trace_lift w hw (W.base u) (W.base_fixed u) (W.base_depth u)
  exact ⟨z,hz,by rw [ht, sub_sub_cancel]; exact hu⟩

private theorem coordinates (t : T) (ht : t ∈ R)
    (x : W.S) (hx : x ∈ W.J.ball (lower r)) (y : W.S) (hy : y ∈ W.J.ball (lower r)) :
    D.split (D.decomp (t,x,y)) = W.J.diagonal (D.torus t) * W.J.off x y := by
  rw [D.product t ht x hx y hy, map_mul, D.diagonal t ht, D.off x hx y hy]

/-- The scalar character value. The surviving transverse character is
trivial by trace orthogonality of the off-diagonal summands. -/
theorem heisenberg (t : T) (ht : t ∈ R)
    (x : W.S) (hx : x ∈ W.J.ball (lower r)) (y : W.S) (hy : y ∈ W.J.ball (lower r)) :
    D.τ (D.decomp (t,x,y)) =
      if upper r ≤ W.J.v x ∧ upper r ≤ W.J.v y then D.τ 1 * D.θ₀ t else 0 := by
  have ht' := D.on_torus t ht
  have hm := D.shallow.mul_mem (D.nested ht') (D.on_transverse x hx y hy)
  have hd : D.mult t * D.transverse x y ∈ D.deep ↔ D.transverse x y ∈ D.deep :=
    D.deep.mul_mem_cancel_left ht'
  rw [D.product t ht x hx y hy, D.restriction _ hm, hd]
  by_cases h : D.transverse x y ∈ D.deep
  · rw [if_pos h, if_pos ((D.deep_iff x hx y hy).mp h), D.multiplicative _ ht' _ h, D.torus_value t ht,
      D.linear x hx y hy h, D.off x hx y hy, W.J.trace_orthogonal, D.trivial, mul_one]
  · rw [if_neg h, if_neg (fun hc => h ((D.deep_iff x hx y hy).mpr hc))]

private theorem degree : χ 1 = (Fintype.card D.I:ℂ) * D.τ 1 := by
  rw [D.induction, classFunction]
  have hc i h : D.rep i * D.embed h * (D.rep i)⁻¹ = 1 ↔ h = 1 := by
    constructor
    · intro e
      apply D.injective
      rw [map_one]
      apply mul_left_cancel (a := D.rep i)
      rw [mul_one]
      exact (mul_inv_eq_one.mp e)
    · intro e
      rw [e, map_one, mul_one, mul_inv_cancel]
  simp [hc, nsmul_eq_mul]

private theorem on_scalar (g : G) (hg : g ∈ E) :
    χ g = classFunction univ D.B D.element (fun _ => D.value) g := by
  rw [D.induction, classFunction, classFunction]
  apply sum_congr rfl
  intro i _
  symm
  apply sum_subset (subset_univ _)
  intro h _ hn
  apply if_neg
  intro e
  apply hn
  apply (D.mem i h).mp
  change D.element i h ∈ E
  rw [e]
  exact hg

private theorem bijective :
    Set.BijOn D.decomp ↑(R ×ˢ (W.J.ball (lower r) ×ˢ W.J.ball (lower r))) ↑D.B := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,x,y⟩ h
    simp only [mem_coe, mem_product] at h
    exact D.in_scalar t h.1 x h.2.1 y h.2.2
  · rintro ⟨t,x,y⟩ h ⟨s,a,b⟩ h' e
    simp only [mem_coe, mem_product] at h h'
    have he := (D.coordinates t h.1 x h.2.1 y h.2.2).symm.trans
      ((congrArg D.split e).trans (D.coordinates s h'.1 a h'.2.1 b h'.2.2))
    obtain ⟨ht,hx,hy⟩ := W.J.coordinates he
    rw [D.torus_injective ht,hx,hy]
  · intro h hh
    obtain ⟨t,ht,x,hx,y,hy,he⟩ := D.spans h hh
    exact ⟨(t,x,y),by simp only [mem_coe, mem_product, ht, hx, hy, and_self],he⟩

/-- Passage from the ordinary induced character formula and the
Heisenberg character to scalar coordinates for the weighted matrix sum. -/
def scalar (hinv : ∀ a x, P (a*x*a⁻¹) = P x)
    (hd : χ 1 = dimension q r) (hn : ∃ u, W.ν (W.base u) ≠ 1) :
    Scalar q r M P χ p θ E R where
  I := D.I
  H := D.H
  B := D.B
  conj := D.element
  mem := fun i u hu => (D.mem i u).mpr hu
  phase := fun h => P (D.embed h)
  invariant := fun i h _ => hinv _ _
  τ := D.value
  dim := D.τ 1
  index := hd.symm.trans D.degree
  induce := D.on_scalar
  S := W.S
  J := W.J
  ν := W.ν
  primitive := primitive hn
  decomp := D.decomp
  covers := D.bijective
  trace := by
    intro t ht x hx y hy
    rw [D.phase, D.coordinates t ht x hx y hy, W.J.trace_off, W.J.trace_diagonal, D.phase_t]
  character := by
    intro t ht x hx y hy
    rw [value, D.heisenberg t ht x hx y hy, D.coordinates t ht x hx y hy, W.J.det_off,
      W.J.det_diagonal, map_mul, D.norm_twist]
    split <;> ring

end InducingTable
end
end GL3LLC.LocalUnram
