import GL3LLC.LocalStandardPole
import GL3LLC.ClassicalLanglandsQuotients

/-!
# Local induction and ordered pairs with a Steinberg block

The only potential cancellation for the 2+1 order comes from the
last character. The opposite Jacquet calculation detects this root.
For 1+2 use transpose-inverse and the same argument on the dual side.
This works uniformly in the linked and unlinked cases.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.LocalStandard

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V]

def actual (a : IrrClass F) (ψ : LocalAddCharData F) (s : ℂ) := datum a.out.rep ψ s

theorem actual_cls (A : Irr F) (ψ : LocalAddCharData F) (s : ℂ) :
    actual A.cls ψ s = datum A.rep ψ s := by
  obtain ⟨e⟩ := (Irr.cls_eq_iff A.cls.out A).mp (Quotient.out_eq _)
  exact datum_iso e _ _

/-- Identification of the project's class functions with the same
Godement–Jacquet functions on a representative. -/
axiom standard_class (a : IrrClass F) (ha : a.Admissible)
    (ψ : LocalAddCharData F) (s : ℂ) :
    a.standardL s = (actual a ψ s).L (point F s) ∧
    a.standardEpsilon ψ s = (actual a ψ s).eps

/-- The two conventions for the standard supercuspidal functions use
the same representation, trace pairing and self-dual measure. -/
axiom standard_super_two (A : RankTwo.Auto F) (ψ : LocalAddCharData F) (s : ℂ) :
    (datum A.rep ψ s).L (point F s) = A.cls.standardL s ∧
    (datum A.rep ψ s).eps = A.cls.standardEpsilon ψ s

axiom standard_super_three (A : RankThree.Auto F) (ψ : LocalAddCharData F) (s : ℂ) :
    (datum A.rep ψ s).L (point F s) = A.cls.standardL s ∧
    (datum A.rep ψ s).eps = A.cls.standardEpsilon ψ s

def KnownTwo (ρ : Representation ℂ (RankTwo.Group2 F) V) : Prop :=
  (∃ A : RankTwo.Auto F, Nonempty (Representation.Equiv ρ A.rep)) ∨
  (∃ χ, Nonempty (Representation.Equiv ρ (stTwo χ))) ∨
   ∃ χ, Nonempty (Representation.Equiv ρ (detN χ 2))

/-- Dro26, Lemma 5.3.1. Equality of the primal divisor requires
irreducibility of the whole induction in this input. -/
structure Induction (D E : Factor) (X : ℂ) (I : Prop) : Prop where
  sub : D.Subquotient E X
  nonzero : 0 ∉ E.dual
  whole : I → D.roots = E.roots

theorem Induction.eq {D E : Factor} {X : ℂ} {I : Prop}
    (h : Induction D E X I) (hn : X ≠ 0) (hi : I) : D = E :=
  h.sub.gamma.eq_of_roots hn h.nonzero (h.whole hi)

/-- Local induction, parabolic of type (2,1). -/
axiom induction21 (π : Fˣ) (hπ : ord F (π : F) = 1) (a : IrrClass F)
    (ρ : Representation ℂ (RankTwo.Group2 F) V) (hρ : KnownTwo ρ)
    (η : ContinuousQuasiChar F) (h : IndQuotient upper21 (pair21 ρ η) a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    Induction (actual a ψ s) ((datum ρ ψ s).product (line η π ψ s 0)) (point F s)
      (indRep upper21 (pair21 ρ η)).IsIrreducible

/-- Local induction, parabolic of type (1,2). Commutative products are
written in rank-two-first order on both sides. -/
axiom induction12 (π : Fˣ) (hπ : ord F (π : F) = 1) (a : IrrClass F)
    (ρ : Representation ℂ (RankTwo.Group2 F) V) (hρ : KnownTwo ρ)
    (η : ContinuousQuasiChar F) (h : IndQuotient upper12 (pair12 η ρ) a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    Induction (actual a ψ s) ((datum ρ ψ s).product (line η π ψ s 0)) (point F s)
      (indRep upper12 (pair12 η ρ)).IsIrreducible

/-- Local induction, three inducing lines. -/
axiom induction111 (π : Fˣ) (hπ : ord F (π : F) = 1) (a : IrrClass F)
    (χ η ξ : ContinuousQuasiChar F) (h : IndQuotient borel (chars χ η ξ) a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    Induction (actual a ψ s)
      (((line χ π ψ s 0).product (line η π ψ s 0)).product (line ξ π ψ s 0))
      (point F s) (indRep borel (chars χ η ξ)).IsIrreducible

/-- Zelevinsky (1980), Theorems 4.2 and 9.7(a). A supercuspidal of
rank two and a character belong to different cuspidal lines. -/
axiom unlinked_super (A : RankTwo.Auto F) (η : ContinuousQuasiChar F) :
    (indRep upper21 (pair21 A.rep η)).IsIrreducible ∧
    (indRep upper12 (pair12 η A.rep)).IsIrreducible

def IsDual (a d : IrrClass F) : Prop :=
  ∀ f : Group3 F → ℂ, IsCoefficient F d.out.rep f ↔
    IsCoefficient F a.out.rep (fun g => f g⁻¹)

/-- Transpose-inverse duality for the opposite order of the blocks,
JPSS79 §6.2.6. No assertion about factors. -/
axiom transpose_inverse (a : IrrClass F) (χ η : ContinuousQuasiChar F)
    (h : IndQuotient upper12 (pair12 η (stTwo χ)) a) :
    ∃ d : IrrClass F, IsDual a d ∧ IndQuotient upper21 (pair21 (stTwo χ⁻¹) η⁻¹) d

/-- Definition of the dual divisor in the variable X. -/
axiom dual_roots (a d : IrrClass F) (h : IsDual a d) (ψ : LocalAddCharData F) (s : ℂ) :
    (actual a ψ s).dual = (actual d ψ s).roots.map (fun r => (residueCard F : ℂ) / r)

theorem line_exponent (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ) :
    ABlock.exponent (.line χ m : ABlock F) π =
      -Real.log ‖(χ π : ℂ)‖ / Real.log (residueCard F : ℝ) := by
  have h : ABlock.Scalar (.line χ m : ABlock F) (χ ^ (m+1)) := rfl
  rw [ABlock.exponent,h.omega_eq]
  simp only [Block.dim,ContinuousMonoidHom.pow_apply,Units.val_pow_eq_pow_val,norm_pow,Real.log_pow]
  rw [← mul_neg, ← div_div, mul_div_cancel_left₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0)]

theorem ordered_norm {χ η : ContinuousQuasiChar F} {m n : ℕ} {π : Fˣ}
    (h : Ordered π [.line χ m,.line η n]) : ‖(χ π : ℂ)‖ ≤ ‖(η π : ℂ)‖ := by
  have hq : 1 < (residueCard F : ℝ) := by exact_mod_cast one_lt_residueCard F
  simp [Ordered,line_exponent,ge_iff_le] at h
  have he := neg_le_neg_iff.mp ((div_le_div_iff_of_pos_right (Real.log_pos hq)).mp h)
  exact (Real.log_le_log_iff (norm_pos_iff.mpr (χ π).ne_zero)
    (norm_pos_iff.mpr (η π).ne_zero)).mp he

theorem line_dual_bound (η : ContinuousQuasiChar F) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    ∀ r ∈ (line η π ψ s 0).dual, ‖(η π : ℂ)‖ < ‖r‖ := by
  simpa only [specialFactor,Nat.cast_zero,neg_zero,zero_div] using
    (specialFactor_bounded η 0 π ψ s).2

theorem st_first (π : Fˣ) (hπ : ord F (π : F) = 1) (a : IrrClass F)
    (χ η : ContinuousQuasiChar F) (h : IndQuotient upper21 (pair21 (stTwo χ) η) a)
    (hn : ‖(χ π : ℂ)‖ ≤ ‖(η π : ℂ)‖) (ψ : LocalAddCharData F) (s : ℂ) :
    actual a ψ s = (specialFactor χ 1 π ψ s).product (line η π ψ s 0) := by
  have hi := induction21 π hπ a (stTwo χ) (.inr (.inl ⟨_,⟨.refl _⟩⟩)) η h ψ s
  have hs : datum (stTwo χ) ψ s = specialFactor χ 1 π ψ s := steinberg χ 1 π hπ ψ s
  rw [hs] at hi
  apply hi.sub.eq_of_poles (point_ne s) hi.nonzero
  intro r hr hd
  have hb := specialFactor_bounded χ 1 π ψ s
  have hlt : ‖(χ π : ℂ)‖ < ‖r‖ := by
    rcases Multiset.mem_add.mp hd with hx|hx
    · exact hb.2 _ hx
    · exact hn.trans_lt (line_dual_bound η π ψ s r hx)
  have hne : r ∉ (specialFactor χ 1 π ψ s).roots := fun h' => hlt.not_ge (hb.1 _ h')
  have hl : r ∈ (line η π ψ s 0).roots := (Multiset.mem_add.mp hr).resolve_left hne
  by_cases hu : Unram η
  · have hr' : r = (η π : ℂ) := by simpa [line,hu] using hl
    constructor
    · rw [hr']
      have ha : a.out.cls = a := Quotient.out_eq _
      exact quotient_pole a.out χ η (by rwa [ha]) hu π hπ ψ s
    · rw [Factor.product]
      simp only [Multiset.count_add,Multiset.count_eq_zero.mpr hne]
      simp [line,hu,hr']
  · simp [line,hu] at hl

theorem dual_line (χ : ContinuousQuasiChar F) (π : Fˣ) (ψ : LocalAddCharData F)
    (s z : ℂ) : ((line χ⁻¹ π ψ s z).roots.map (fun r => (residueCard F : ℂ) / r)) =
      (line χ π ψ s (-z)).dual := by
  have hi : Unram χ⁻¹ ↔ Unram χ := by simp [Unram]
  by_cases hu : Unram χ
  · simp only [line,if_pos hu,if_pos (hi.mpr hu), Multiset.map_singleton,
      show χ⁻¹ π = (χ π)⁻¹ from rfl,Units.val_inv_eq_inv_val,
      sub_neg_eq_add,Complex.cpow_add _ _ (residue_ne_zero F),Complex.cpow_one,
      Complex.cpow_neg,div_eq_mul_inv,mul_inv,inv_inv]
    congr 1
    ring
  · simp [line,hu,mt hi.mp hu]

theorem st_last (π : Fˣ) (hπ : ord F (π : F) = 1) (a : IrrClass F)
    (χ η : ContinuousQuasiChar F) (h : IndQuotient upper12 (pair12 η (stTwo χ)) a)
    (hn : ‖(η π : ℂ)‖ ≤ ‖(χ π : ℂ)‖) (ψ : LocalAddCharData F) (s : ℂ) :
    actual a ψ s = (specialFactor χ 1 π ψ s).product (line η π ψ s 0) := by
  obtain ⟨d,hd,hq⟩ := transpose_inverse a χ η h
  have hn' : ‖(χ⁻¹ π : ℂ)‖ ≤ ‖(η⁻¹ π : ℂ)‖ := by
    simp only [show χ⁻¹ π = (χ π)⁻¹ from rfl,show η⁻¹ π = (η π)⁻¹ from rfl,
      Units.val_inv_eq_inv_val,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr (η π).ne_zero) hn
  have he := dual_roots a d hd ψ s
  rw [st_first π hπ d χ⁻¹ η⁻¹ hq hn' ψ s] at he
  have hi := induction12 π hπ a (stTwo χ) (.inr (.inl ⟨_,⟨.refl _⟩⟩)) η h ψ s
  have hs : datum (stTwo χ) ψ s = specialFactor χ 1 π ψ s := steinberg χ 1 π hπ ψ s
  rw [hs] at hi
  apply hi.sub.gamma.eq_of_roots (point_ne s) hi.nonzero
  have hd' : (actual a ψ s).dual =
      ((specialFactor χ 1 π ψ s).product (line η π ψ s 0)).dual := by
    rw [he]
    simp only [Factor.product,specialFactor,Multiset.map_add,dual_line,neg_zero,neg_div]
  have hc := hi.sub.gamma.2
  rw [hd'] at hc
  exact add_right_cancel hc

end
end GL3LLC.Full.LocalStandard

