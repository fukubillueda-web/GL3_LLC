import GL3LLC.LocalUnramClasses
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Left cosets of a common centralizer

A faithful torus homomorphism gives the indexing equivalence. The
centralizer calculation implies injectivity on representatives. The
orbit condition is then ordinary conjugacy in the matrix group.
-/

namespace GL3LLC.LocalUnram.EllipticCoord

noncomputable section
open scoped Classical

variable {G T : Type} [Group G] [CommGroup T] [Fintype G]
  {P : G → ℂ} {p : T → ℂ} {E : Finset G} {R : Finset T} (e : T →* G)
  (hm : ∀ a t, t ∈ R → a * e t * a⁻¹ ∈ E)
  (hp : ∀ t ∈ R, P (e t) = p t)
  (hc : ∀ t ∈ R, ∀ g, g * e t = e t * g → ∃ b, e b = g)

omit [Fintype G] in
include hc in
theorem same_coset (g h : G) (t : T) (ht : t ∈ R) :
    g * e t * g⁻¹ = h * e t * h⁻¹ ↔ (g : G ⧸ e.range) = (h : G ⧸ e.range) := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  constructor
  · intro he
    apply hc t ht
    calc
      _ = g⁻¹ * (h * e t * h⁻¹) * h := by group
      _ = _ := by rw [← he]; group
  · rintro ⟨b, hb⟩
    have he : (g⁻¹ * h) * e t = e t * (g⁻¹ * h) := by
      rw [← hb, ← map_mul, mul_comm, map_mul]
    calc
      _ = g * (e t * (g⁻¹ * h)) * h⁻¹ := by group
      _ = _ := by rw [← he]; group

def family (hm : ∀ a t, t ∈ R → a * e t * a⁻¹ ∈ E)
    (hp : ∀ t ∈ R, P (e t) = p t)
    (hc : ∀ t ∈ R, ∀ g, g * e t = e t * g → ∃ b, e b = g) :
    Family P p E R where
  I := G ⧸ e.range
  fi := Fintype.ofFinite _
  rep := Quotient.out
  el := e
  mem i := hm (Quotient.out i)
  trace := hp
  separates := by
    intro t ht i j h
    exact (QuotientGroup.out_eq' i).symm.trans
      (((same_coset e hc _ _ t ht).mp h).trans (QuotientGroup.out_eq' j))

theorem family_iff (t : T) (ht : t ∈ R) (g : G) :
    (family e hm hp hc).contains t g ↔ IsConj (e t) g := by
  rw [isConj_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Quotient.out i, hi⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a : G ⧸ e.range), ((same_coset e hc _ _ t ht).mpr (QuotientGroup.out_eq' _)).trans ha⟩

def cosetEquiv (he : Function.Injective e) :
    G ≃ (family e hm hp hc).I × T :=
  Subgroup.groupEquivQuotientProdSubgroup.trans
    (Equiv.prodCongr (Equiv.refl (G ⧸ e.range)) (MonoidHom.ofInjective he).symm.toEquiv)

omit [CommGroup T] in
theorem orbit_three (a b c : T) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Q : T → Prop) (hq : ∀ u ∈ R, Q u ↔ u = a ∨ u = b ∨ u = c)
    (θ : T → ℂ) (z : ℂ) (hz : z = θ a + θ b + θ c) :
    ∃ t : Fin 3 → T, Function.Injective t ∧ (∀ i, t i ∈ R) ∧
      (∀ u ∈ R, Q u ↔ u ∈ Set.range t) ∧ z = ∑ i, θ (t i) := by
  refine ⟨![a,b,c], ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [ha,hb,hc]
  · intro u hu
    rw [hq u hu]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
  · simp [Fin.sum_univ_succ,hz,add_assoc]

/-- Assemble the table from a torus embedding, the centralizer and
conjugacy calculations, and the character value on the torus. -/
def assemble (he : Function.Injective e)
    (s : T → T) (hs : ∀ t ∈ R, s t ∈ R)
    (h1 : ∀ t ∈ R, t ≠ s t) (h2 : ∀ t ∈ R, t ≠ s (s t))
    (hsur : ∀ x ∈ E, ∃ t ∈ R, IsConj (e t) x)
    (hconj : ∀ t ∈ R, ∀ u, IsConj (e t) (e u) ↔ u = t ∨ u = s t ∨ u = s (s t))
    (f : G → ℂ) (θ : T → ℂ) (hinv : ∀ x a, f (a * x * a⁻¹) = f x)
    (hval : ∀ t ∈ R, f (e t) = θ t + θ (s t) + θ (s (s t))) :
    RegularTable P f p θ E R where
  C := family e hm hp hc
  cosets := cosetEquiv e hm hp hc he
  orbit := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hsur x hx
    have ht' := hs t ht
    refine orbit_three t (s t) (s (s t)) ht ht' (hs _ ht') (h1 _ ht) (h2 _ ht) (h1 _ ht')
      (fun u => (family e hm hp hc).contains u x) ?_ θ (f x) ?_
    · intro u hu
      rw [family_iff _ _ _ _ u hu, ← hconj t ht u]
      exact ⟨fun h => htx.trans h.symm, fun h => h.symm.trans htx⟩
    · obtain ⟨a,rfl⟩ := isConj_iff.mp htx
      rw [hinv]
      exact hval t ht

end
end GL3LLC.LocalUnram.EllipticCoord
