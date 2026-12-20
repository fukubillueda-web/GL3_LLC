import GL3LLC.FourierSmooth
import GL3LLC.LaurentResidueCharacter

/-!
# Laumon's local transforms on a simple Weil representation

We first take a finite-image unramified twist. At that point Laumon's
functors are applied to a Galois module. After proving smoothness of
the simple output we undo the twist. The two parameters are uniformizers
of two copies of k((X)), so the action of an unramified line is the
same on both sides.

For the geometric inputs see Laumon (1987), §§2.1.2 and 2.4, especially
Definition 2.4.2.3 and Theorem 2.4.3 (i), (iii). The monodromy input is
Grothendieck's local monodromy theorem.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil MonomialInduction CategoryTheory
noncomputable section

inductive Source
  | zero
  | infinity

/-- Source parameter b at zero, and b⁻¹ at infinity. -/
def Source.rank (o : Source) (d m : ℕ) : ℕ :=
  match o with
  | .zero => d + m
  | .infinity => m - d

/-- For a simple module there is just one slope, Swan divided by rank.
Only the transform from infinity requires this slope to exceed one. -/
def Source.allowed (o : Source) (d m : ℕ) : Prop :=
  o = .infinity → d < m

theorem Source.rank_pos (o : Source) (d m : ℕ) (hd : 0 < d)
    (h : o.allowed d m) : 0 < o.rank d m := by
  cases o with
  | zero => exact Nat.add_pos_left hd _
  | infinity => exact Nat.sub_pos_of_lt (h rfl)

variable (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1) (o : Source)
  (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V)
  (hf : Set.Finite (Set.range V.ρ))
  (ha : o.allowed (Module.finrank ℂ V) (swan k⸨X⸩ V))

namespace Laumon

/-- The first vanishing-cycle stalk of 2.4.2.3 with kernel ψ(b/t).
Only its values on smooth finite-image representations are used.
An auxiliary ℓ different from p and a coefficient identification with ℂ
are fixed throughout. -/
axiom cycles (k : Type) [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (ψ : FiniteAddChar (ZMod p)) (o : Source) (V : FDRep ℂ (W k⸨X⸩)) :
    FDRep ℂ (W k⸨X⸩)

/-- Laumon 2.4.3 (i),(iii), b) and c), on simple inputs in the
indicated range. The equivalences identify subobject lattices since
each slope range is closed under subobjects (2.1.2.4–5). -/
axiom cycles_equivalence (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ V)
    (hi : Irreducible k⸨X⸩ V) (hf : Set.Finite (Set.range V.ρ))
    (ha : o.allowed (Module.finrank ℂ V) (swan k⸨X⸩ V)) :
    Module.finrank ℂ (cycles k ψ o V) = o.rank (Module.finrank ℂ V) (swan k⸨X⸩ V) ∧
    Nonempty (Subrepresentation V.ρ ≃o Subrepresentation (cycles k ψ o V).ρ) ∧
    (smooth k⸨X⸩ (cycles k ψ o V) → swan k⸨X⸩ (cycles k ψ o V) = swan k⸨X⸩ V)

/-- Grothendieck's monodromy theorem for this ℓ-adic stalk.
On an open subgroup of inertia the exponential of the monodromy
operator fixes its kernel. -/
axiom cycles_monodromy (hψ : ψ ≠ 1) (hs : smooth k⸨X⸩ V)
    (hf : Set.Finite (Set.range V.ρ)) :
    ∃ (N : Module.End ℂ (cycles k ψ o V)) (S : Finset (AlgebraicClosure k⸨X⸩)),
      IsNilpotent N ∧ ∀ g, small k⸨X⸩ S g → ∀ v, N v = 0 → (cycles k ψ o V).ρ g v = v

include hψ hs hi hf ha in
theorem cycles_simple :
    let R := cycles k ψ o V
    smooth k⸨X⸩ R ∧ Irreducible k⸨X⸩ R ∧
      Module.finrank ℂ R = o.rank (Module.finrank ℂ V) (swan k⸨X⸩ V) ∧
      swan k⸨X⸩ R = swan k⸨X⸩ V := by
  obtain ⟨hd,⟨e⟩,hw⟩ := cycles_equivalence k ψ o V hψ hs hi hf ha
  have hir := simple_of_subobjects _ _ hi _ e (by rw [hd]; exact o.rank_pos _ _ hi.2 ha)
  obtain ⟨N,S,hn,hS⟩ := cycles_monodromy k ψ o V hψ hs hf
  have hsm := smooth_of_monodromy _ _ hir N hn S hS
  exact ⟨hsm,hir,hd,hw hsm⟩

end Laumon

/-- The unramified character used to realize a simple Weil
representation by a finite one. -/
def normalize (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V) : W k⸨X⸩ →* ℂˣ :=
  (exists_finite_unramified_twist _ V hs hi).choose

theorem normalize_spec (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V) :
    let μ := normalize k V hs hi
    unramified k⸨X⸩ μ ∧ smooth k⸨X⸩ (twist V μ) ∧ Set.Finite (Set.range (twist V μ).ρ) :=
  (exists_finite_unramified_twist _ V hs hi).choose_spec

/-- Laumon's transform extended to simple smooth Weil representations
by taking out an unramified line. -/
def transform (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V) : FDRep ℂ (W k⸨X⸩) :=
  let μ := normalize k V hs hi
  twist (Laumon.cycles k ψ o (twist V μ)) μ⁻¹

include hψ hs hi ha in
theorem transform_simple :
    let R := transform k ψ o V hs hi
    smooth k⸨X⸩ R ∧ Irreducible k⸨X⸩ R ∧
      Module.finrank ℂ R = o.rank (Module.finrank ℂ V) (swan k⸨X⸩ V) ∧
      swan k⸨X⸩ R = swan k⸨X⸩ V := by
  obtain ⟨φ,_⟩ := CubicResidueData.exists_conductor_neg_one k⸨X⸩
  let μ := normalize k V hs hi
  obtain ⟨hu,hsm,hf⟩ := normalize_spec k V hs hi
  have hin : unramified k⸨X⸩ μ⁻¹ := fun g hg => by
    rw [MonoidHom.inv_apply,show μ g = 1 from hu g hg,inv_one]
  have hsw := swan_unramified _ V hs φ μ hu
  have hdim := finrank_twist V μ
  obtain ⟨hr,hj,hd,hw⟩ := Laumon.cycles_simple k ψ hψ o (twist V μ) hsm
    (CubicWeil.irreducible_twist _ _ _ hi) hf (by rwa [hdim,hsw])
  refine ⟨smooth_unramified_twist _ _ hr _ hin,CubicWeil.irreducible_twist _ _ _ hj,?_,?_⟩
  · exact (finrank_twist _ _).trans (hd.trans (by rw [hdim,hsw]))
  exact (swan_unramified _ _ hr φ _ hin).trans (hw.trans hsw)

end
end GL3LLC.Fourier
