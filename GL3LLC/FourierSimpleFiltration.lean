import GL3LLC.FourierVirtual
import GL3LLC.FourierFiberDeterminant

/-!
# Induction on smooth Weil modules

A nonzero reducible Weil module has a smooth proper submodule and a
smooth quotient of smaller dimension. This gives induction through short
exact sequences, even when the representation is not semisimple. For a
simple input, the local transform from zero has rank larger than its
Swan conductor, so its determinant is tame in every characteristic.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier
open LocalWeil CubicInductionConstant
noncomputable section

section Filtration

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Split off a nonzero proper submodule and pass to the quotient.
Both actions are trivial on the same small subgroup as the original. -/
theorem exists_short_of_not_irreducible (B : WeilObject F) (hb : Nontrivial B.val)
    (hi : ¬ Irreducible F B.val) :
    ∃ A C : WeilObject F, Short A B C ∧
      Module.finrank ℂ A.val < Module.finrank ℂ B.val ∧
      Module.finrank ℂ C.val < Module.finrank ℂ B.val := by
  have hdim : 0 < Module.finrank ℂ B.val := Module.finrank_pos_iff.mpr hb
  unfold LocalWeil.Irreducible at hi
  rw [and_iff_left hdim] at hi
  push Not at hi
  obtain ⟨U,hU,h₀,h₁⟩ := hi
  have hs : ∀ g, U ≤ U.comap (B.val.ρ g) := fun g _ hx => hU g _ hx
  let A := FDRep.of (Representation.subrepresentation B.val.ρ U hs)
  let C := FDRep.of (Representation.quotient B.val.ρ U hs)
  obtain ⟨S,hS⟩ := B.property
  have ha : smooth F A := by
    refine ⟨S,fun g hg => LinearMap.ext fun v => ?_⟩
    exact Subtype.ext (LinearMap.congr_fun (hS g hg) v.val)
  have hc : smooth F C := by
    refine ⟨S,fun g hg => LinearMap.ext fun v => ?_⟩
    obtain ⟨x,rfl⟩ := U.mkQ_surjective v
    exact congrArg U.mkQ (LinearMap.congr_fun (hS g hg) x)
  refine ⟨⟨A,ha⟩,⟨C,hc⟩,?_,Submodule.finrank_lt h₁,?_⟩
  · refine ⟨U.subtype,U.mkQ,U.subtype_injective,?_,U.mkQ_surjective,fun _ => rfl,fun _ => rfl⟩
    intro v
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩
  · have hp : 0 < Module.finrank ℂ U :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h₀)
    change Module.finrank ℂ (B.val ⧸ U) < _
    exact U.finrank_quotient_add_finrank ▸ Nat.lt_add_of_pos_right hp

/-- Induction on smooth Weil modules by the simple factors of a finite
filtration. No invariance of the predicate under isomorphism is needed. -/
theorem simple_induction (P : WeilObject F → Prop)
    (h0 : ∀ V : WeilObject F, Subsingleton V.val → P V)
    (hi : ∀ V : WeilObject F, Irreducible F V.val → P V)
    (hshort : ∀ A B C : WeilObject F, Short A B C → P A → P C → P B)
    (V : WeilObject F) : P V := by
  induction hn : Module.finrank ℂ V.val using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases subsingleton_or_nontrivial V.val with hv | hv
    · exact h0 V hv
    by_cases hir : Irreducible F V.val
    · exact hi V hir
    obtain ⟨A,C,h,hA,hC⟩ := exists_short_of_not_irreducible V hv hir
    rw [hn] at hA hC
    exact hshort A V C h (ih _ hA A rfl) (ih _ hC C rfl)

end Filtration

/-- The determinant of the transform from zero kills principal units.
The strict inequality between Swan conductor and rank is valid also
for a tame input. -/
theorem transform_zero_det_tame (k : Type) [Field k] [Finite k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (ψ : FiniteAddChar (ZMod p)) (hψ : ψ ≠ 1)
    (V : FDRep ℂ (W k⸨X⸩)) (hs : smooth k⸨X⸩ V) (hi : Irreducible k⸨X⸩ V)
    (g : W k⸨X⸩) (hg : recMap k⸨X⸩ g ∈ unitFiltration k⸨X⸩ 1) :
    determinantCharacter (transform k ψ .zero V hs hi) g = 1 := by
  obtain ⟨hs',hi',hd,hw⟩ := transform_simple k ψ hψ .zero V hs hi (by simp [Source.allowed])
  obtain ⟨χ,hχ⟩ := determinant_lift k⸨X⸩ _ hs'
  have h := determinant_swan_le k⸨X⸩ _ hs' hi' (canonicalLocalQuasiCharData _ χ) hχ
  rw [hd,hw,Source.rank] at h
  have ht : QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ 1 := by
    apply (sw_le_iff_trivial χ 0).mp
    by_contra! hpos
    have hle := (Nat.le_mul_of_pos_right _ hpos).trans h
    have := hi.2
    omega
  rw [hχ,lift_apply]
  exact ht _ hg

end
end GL3LLC.Fourier
