import GL3LLC.WeilLevel
import GL3LLC.FourierParameter

/-!
# Inverse local Fourier transform and geometric restriction

Laumon 2.4.3 gives the two quasi-inverses on the indicated slope
ranges. The kernel is ψ(b/t). The sign pullback and the Tate twist
are included in the inverse. We compare the two functors on the
strictly local stalks, before descent of the Frobenius actions.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil MonomialInduction

noncomputable section

def Source.target (o : Source) (d m : ℕ) : Prop :=
  match o with
  | .zero => m < d
  | .infinity => d < m

def Source.inverseRank (o : Source) (d m : ℕ) : ℕ :=
  match o with
  | .zero => d - m
  | .infinity => m - d

theorem Source.inverseRank_pos (o : Source) (d m : ℕ) (h : o.target d m) :
    0 < o.inverseRank d m := by
  cases o <;> exact Nat.sub_pos_of_lt h

theorem target_range (m : ℕ) (hp : ¬ 3 ∣ m) :
    (source m).target 3 m ∧ (source m).inverseRank 3 m = r m := by
  have h : m ≠ 3 := by rintro rfl; exact hp (dvd_refl _)
  unfold source r
  split <;> simp only [Source.target,Source.inverseRank] <;> omega

namespace Laumon

variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (o : Source)
  (R : FDRep ℂ (W k⸨X⸩))

/-- Laumon 2.4.3 (i)c and (iii)c, the signed Tate-twisted
quasi-inverse applied to a representation on the target trait. -/
axiom inverseCycles (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (ψ : FiniteAddChar (ZMod p)) (o : Source) (R : FDRep ℂ (W k⸨X⸩)) :
    FDRep ℂ (W k⸨X⸩)

/-- Rank and Swan, and the correspondence of subobjects in the
inverse equivalence on the target slope range. -/
axiom inverse_equivalence (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ R)
    (hi : Irreducible k⸨X⸩ R) (hf : Set.Finite (Set.range R.ρ))
    (ha : o.target (Module.finrank ℂ R) (swan k⸨X⸩ R)) :
    Module.finrank ℂ (inverseCycles k ψ o R) =
      o.inverseRank (Module.finrank ℂ R) (swan k⸨X⸩ R) ∧
    Nonempty (Subrepresentation R.ρ ≃o Subrepresentation (inverseCycles k ψ o R).ρ) ∧
    (smooth k⸨X⸩ (inverseCycles k ψ o R) → swan k⸨X⸩ (inverseCycles k ψ o R) = swan k⸨X⸩ R)

/-- Grothendieck's monodromy theorem on this inverse stalk, in
the same kernel form as cycles_monodromy. -/
axiom inverse_monodromy (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ R)
    (hf : Set.Finite (Set.range R.ρ)) :
    ∃ (N : Module.End ℂ (inverseCycles k ψ o R)) (S : Finset (AlgebraicClosure k⸨X⸩)),
      IsNilpotent N ∧ ∀ g, small k⸨X⸩ S g → ∀ v, N v = 0 → (inverseCycles k ψ o R).ρ g v = v

/-- Laumon 2.4.3 on the geometric traits. Isomorphism of the two
objects on either side is tested on inertia. The stalk is computed
in the strict henselization (SGA 7 II XIII 2.1.3). -/
axiom geometric_equivalence (hψ : ψ ≠ 1) (V : FDRep ℂ (W k⸨X⸩))
    (hs : smooth k⸨X⸩ V) (hi : irreducibleOnInertia k⸨X⸩ V)
    (hf : Set.Finite (Set.range V.ρ)) (ha : o.allowed (Module.finrank ℂ V) (swan k⸨X⸩ V))
    (hs' : smooth k⸨X⸩ R) (hi' : irreducibleOnInertia k⸨X⸩ R)
    (hf' : Set.Finite (Set.range R.ρ)) (ha' : o.target (Module.finrank ℂ R) (swan k⸨X⸩ R)) :
    InertiaIso k⸨X⸩ (cycles k ψ o V) R ↔ InertiaIso k⸨X⸩ V (inverseCycles k ψ o R)

include hψ in
theorem inverse_simple (hs : smooth k⸨X⸩ R)
    (hi : Irreducible k⸨X⸩ R) (hf : Set.Finite (Set.range R.ρ))
    (ha : o.target (Module.finrank ℂ R) (swan k⸨X⸩ R)) :
    let V := inverseCycles k ψ o R
    smooth k⸨X⸩ V ∧ Irreducible k⸨X⸩ V ∧
      Module.finrank ℂ V = o.inverseRank (Module.finrank ℂ R) (swan k⸨X⸩ R) ∧
      swan k⸨X⸩ V = swan k⸨X⸩ R := by
  obtain ⟨hd,⟨e⟩,hw⟩ := inverse_equivalence k ψ o R hψ hs hi hf ha
  have hir := simple_of_subobjects _ _ hi _ e (by rw [hd]; exact o.inverseRank_pos _ _ ha)
  obtain ⟨N,S,hn,hS⟩ := inverse_monodromy k ψ o R hψ hs hf
  have hsm := smooth_of_monodromy _ _ hir N hn S hS
  exact ⟨hsm,hir,hd,hw hsm⟩

end Laumon

end
end GL3LLC.Fourier
