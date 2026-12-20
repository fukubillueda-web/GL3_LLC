import GL3LLC.WeilPermutationBound
import GL3LLC.FourierWeilLine

/-!
# Upper breaks of Weil representations

The positive upper groups are tested on all finite Galois quotients.
For integer lower indices i the Herbrand function has value
(|G₁| + ⋯ + |Gᵢ|)/|G₀|. Thus a positive upper index r imposes
membership in Gᵢ₊₁ exactly for the tests with φ(i) < r.

Deligne and Henniart (1981), §§0.3–0.6, pp. 91–92, give the last
jump and the Swan formula for an irreducible representation. We use
this classical input to compare the fixed spaces of the representation,
its determinant and its character twists at each positive index.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction FiniteGaloisRepresentations CubicInductionConstant

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Herbrand's function on integral lower indices. -/
def herbrandAt (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, (Nat.card (lowerSet F L (j+1)) : ℝ)) / Nat.card (lowerSet F L 0)

/-- Inverse limit description of the upper group inside the Weil group.
At r = 0 this is inertia. -/
def upperSet (r : ℝ) : Set (W F) :=
  {g | g ∈ inertia F ∧ ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [IsGalois F L] (j : L →ₐ[F] AlgebraicClosure F) (i : ℕ),
    herbrandAt F L i < r → projection F L j g ∈ lowerSet F L (i+1)}

theorem upperSet_antitone : Antitone (upperSet F) := by
  intro r s hrs g hg
  exact ⟨hg.1,fun L _ _ _ _ _ _ _ _ j i h => hg.2 L j i (h.trans_le hrs)⟩

theorem upperSet_conj (r : ℝ) (g : W F) (hg : g ∈ upperSet F r) (s : W F) :
    s⁻¹ * g * s ∈ upperSet F r := by
  refine ⟨(inertia_normal F).conj_mem' _ hg.1 _, ?_⟩
  intro L _ _ _ _ _ _ _ _ j i hi
  let j' := s.val.toAlgHom.comp j
  have he : projection F L j (s⁻¹ * g * s) = projection F L j' g := by
    ext x
    apply j.injective
    refine (projection_apply F L j (s⁻¹ * g * s) x).trans ?_
    change s.val.symm (g.val (s.val (j x))) = _
    rw [AlgEquiv.symm_apply_eq]
    exact (projection_apply F L j' g x).symm
  rw [he]
  exact hg.2 L j' i hi

variable (V : FDRep ℂ (W F))

def upperFixed (r : ℝ) : Submodule ℂ V where
  carrier := {v | ∀ g ∈ upperSet F r, V.ρ g v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hv hw g hg => by rw [map_add, hv g hg, hw g hg]
  smul_mem' := fun a _ hv g hg => by rw [map_smul, hv g hg]

theorem upperFixed_stable (r : ℝ) (s : W F) (v : V)
    (hv : v ∈ upperFixed F V r) : V.ρ s v ∈ upperFixed F V r := by
  intro g hg
  have he : V.ρ (s⁻¹ * g * s) v = v := hv _ (upperSet_conj F r g hg s)
  have hh := congrArg (V.ρ s) he
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    map_mul, Module.End.mul_apply] at hh
  exact hh

theorem upperFixed_dichotomy (hi : Irreducible F V) (r : ℝ) :
    upperFixed F V r = ⊥ ∨ upperFixed F V r = ⊤ :=
  hi.1 _ (upperFixed_stable F V r)

theorem upperFixed_top (r : ℝ) :
    upperFixed F V r = ⊤ ↔ ∀ g ∈ upperSet F r, V.ρ g = 1 := by
  constructor
  · intro ht g hg
    exact LinearMap.ext fun v => (show v ∈ upperFixed F V r by rw [ht]; trivial) g hg
  · intro h
    exact top_unique fun v _ g hg => by rw [h g hg]; rfl

/-- Deligne–Henniart, *Sur la variation, par torsion, des constantes
locales*, Invent. Math. 64 (1981), §§0.4–0.6, p. 92.
https://publications.ias.edu/sites/default/files/Number43.pdf
Only positive indices are used, so the unramified convention is included. -/
axiom last_jump (hs : smooth F V) (hi : Irreducible F V) :
    ∃ b : ℝ, 0 ≤ b ∧ (swan F V : ℝ) = b * Module.finrank ℂ V ∧
      (0 < b → upperFixed F V b = ⊥) ∧ ∀ r : ℝ, b < r → upperFixed F V r = ⊤

variable (hs : smooth F V) (hi : Irreducible F V)

include hs hi in
/-- The fixed spaces on both sides of the only positive break. -/
theorem single_break (r : ℝ) (hr : 0 < r) :
    (upperFixed F V r = ⊥ ↔ r * Module.finrank ℂ V ≤ (swan F V : ℝ)) ∧
    (upperFixed F V r = ⊤ ↔ (swan F V : ℝ) < r * Module.finrank ℂ V) := by
  obtain ⟨b,_,hb,hbot,htop⟩ := last_jump F V hs hi
  have hn : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast hi.2
  have hne : (⊤ : Submodule ℂ V) ≠ ⊥ := by
    intro he
    have hh := congrArg (fun U : Submodule ℂ V => Module.finrank ℂ U) he
    rw [finrank_top,finrank_bot] at hh
    exact (Nat.ne_of_gt hi.2) hh
  rw [hb, mul_le_mul_iff_left₀ hn, mul_lt_mul_iff_left₀ hn]
  rcases le_or_gt r b with h | h
  · have hz : upperFixed F V r = ⊥ := by
      apply bot_unique
      rw [← hbot (hr.trans_le h)]
      exact fun v hv g hg => hv g (upperSet_antitone F h hg)
    simp [hz,h,not_lt.mpr h,hne.symm]
  simp [htop r h,h,not_le.mpr h,hne]

include hs hi in
theorem upper_trivial (j : ℕ) (hj : 0 < j) :
    (∀ g ∈ upperSet F ((j : ℝ) / Module.finrank ℂ V), V.ρ g = 1) ↔ swan F V < j := by
  have hn : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast hi.2
  rw [← upperFixed_top, (single_break F V hs hi _ (by positivity)).2, div_mul_cancel₀ _ hn.ne']
  exact_mod_cast Iff.rfl

theorem upper_line (ν : LocalQuasiCharData F) (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    (∀ g ∈ upperSet F ((j : ℝ) / n), lift F ν.character g = 1) ↔
      n * (ν.conductor - 1) < j := by
  let D := lineRep (lift F ν.character)
  have hr : (0 : ℝ) < j / (n : ℝ) := by positivity
  have h := (single_break F D (Fourier.smooth_line F ν)
    (Fourier.irreducible_line F ν) _ hr).2
  unfold D at h
  rw [upperFixed_top, Fourier.line_swan F ν, lineRep_finrank, Nat.cast_one, mul_one,
    lt_div_iff₀ (by positivity), mul_comm] at h
  have hh : (∀ g ∈ upperSet F ((j : ℝ) / n), D.ρ g = 1) ↔
      n * (ν.conductor - 1) < j := by exact_mod_cast h
  rw [← hh]
  constructor
  · intro h' g hg
    apply LinearMap.ext
    intro v
    change (lift F ν.character g : ℂ) • v = v
    rw [h' g hg, Units.val_one, one_smul]
  intro h' g hg
  have he := LinearMap.congr_fun (h' g hg) (1 : ℂ)
  apply Units.ext
  change (lift F ν.character g : ℂ) * 1 = 1 at he
  rwa [mul_one] at he

include hs hi in
theorem determinant_swan_le (ω : LocalQuasiCharData F)
    (hω : determinantCharacter V = lift F ω.character) :
    Module.finrank ℂ V * (ω.conductor - 1) ≤ swan F V := by
  let j := swan F V + 1
  have hj : 0 < j := by omega
  apply Nat.le_of_lt_succ
  apply (upper_line F ω _ j hi.2 hj).mp
  intro g hg
  rw [← hω]
  apply Units.ext
  change LinearMap.det (V.ρ g) = 1
  rw [(upper_trivial F V hs hi j hj).mpr (Nat.lt_succ_self _) g hg, map_one]


private theorem upper_twist_inequalities (ν : LocalQuasiCharData F)
    (hs : smooth F V) (hi : Irreducible F V) (j : ℕ) (hj : 0 < j) :
    let n := Module.finrank ℂ V
    let m := swan F V
    let d := n * (ν.conductor - 1)
    let s := swan F (twist V (lift F ν.character))
    (m < j → d < j → s < j) ∧
    (s < j → d < j → m < j) ∧
    (s < j → m < j → d < j) := by
  dsimp only
  have hu := upper_trivial F (twist V (lift F ν.character))
    (smooth_twist F V ν.character hs) (CubicWeil.irreducible_twist F V _ hi) j hj
  rw [finrank_twist] at hu
  rw [← hu, ← upper_trivial F V hs hi _ hj, ← upper_line F ν _ j hi.2 hj]
  refine ⟨?_,?_,?_⟩
  · intro hV hχ g hg
    ext v
    rw [twist_apply, hV g hg, hχ g hg, Units.val_one, one_smul]
    rfl
  · intro ht hχ g hg
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun (ht g hg) v
    rw [twist_apply, hχ g hg, Units.val_one, one_smul] at he
    exact he
  intro ht hV g hg
  haveI : Nontrivial V := Module.finrank_pos_iff.mp hi.2
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have he := LinearMap.congr_fun (ht g hg) v
  rw [twist_apply, hV g hg] at he
  apply Units.ext
  apply smul_left_injective ℂ hv
  exact he.trans (one_smul ℂ v).symm

include hs hi in
theorem upper_twist_bound (ν : LocalQuasiCharData F) :
    swan F (twist V (lift F ν.character)) ≤
      max (swan F V) (Module.finrank ℂ V * (ν.conductor - 1)) := by
  apply Nat.le_of_lt_succ
  exact (upper_twist_inequalities F V ν hs hi _ (Nat.succ_pos _)).1
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))

include hs hi in
/-- When the breaks differ the larger persists. This works in all ranks,
also when one of the two representations is tame. -/
theorem distinct_break_twist (ν : LocalQuasiCharData F)
    (hne : swan F V ≠ Module.finrank ℂ V * (ν.conductor - 1)) :
    swan F (twist V (lift F ν.character)) =
      max (swan F V) (Module.finrank ℂ V * (ν.conductor - 1)) := by
  refine le_antisymm (upper_twist_bound F V hs hi ν) ?_
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]
    by_contra! he
    exact lt_irrefl _ ((upper_twist_inequalities F V ν hs hi _ (Nat.zero_lt_of_lt h)).2.2 he h)
  rw [max_eq_left h.le]
  by_contra! he
  exact lt_irrefl _ ((upper_twist_inequalities F V ν hs hi _ (Nat.zero_lt_of_lt h)).2.1 he h)

end
end GL3LLC.LocalWeil
