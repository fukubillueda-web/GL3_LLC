import GL3LLC.LocalStandardBorel

/-!
# Local standard factors in ranks at most three

This is the local replacement for the ordered-quotient factor input.
The rank-two principal-series proof is in LocalStandardTwo.
In rank three the statement has the same signature as the older
class-level statement. Its proof uses only the local calculations.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.LocalStandard

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem st_three {a : IrrClass F} (h : IsSteinberg a) (χ : ContinuousQuasiChar F)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    actual (a.twist χ) ψ s = specialFactor χ 2 π ψ s := by
  obtain ⟨A,rfl,⟨e⟩⟩ := h
  rw [← Irr.cls_twist,actual_cls]
  have he : GodementJacquet.twist F (Steinberg.rep F 3) χ =
      twistN (Steinberg.rep F 3) χ := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    exact twist_apply F _ _ _
  exact (datum_iso (Section17ActualSelfTwists.inverseDeterminantTwistEquiv χ⁻¹ e.symm) ψ s).trans
    ((congrArg (fun ρ => datum ρ ψ s) he).trans (steinberg χ 2 π hπ ψ s))

theorem Factor.product_eps (A B : Factor) : (A.product B).eps = A.eps * B.eps := rfl

theorem line_L_zero (χ : ContinuousQuasiChar F) (π : Fˣ) (ψ : LocalAddCharData F)
    (s : ℂ) : (line χ π ψ s 0).L (point F s) = characterL χ π s := by
  rw [line_L,add_zero]

theorem line_eps_zero (χ : ContinuousQuasiChar F) (π : Fˣ) (ψ : LocalAddCharData F)
    (s : ℂ) : (line χ π ψ s 0).eps = characterEps χ ψ s := by
  simp [line]

theorem special_eps_value (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (specialFactor χ m π ψ s).eps = segmentEps χ m π ψ s := rfl

def LineBlock : ABlock F → Prop
  | .line _ _ => True
  | _ => False

/-- Ordering is only used for products of character segments. Induction
with a higher-rank supercuspidal block is irreducible in both orders. -/
def LineOrder (π : Fˣ) (l : List (ABlock F)) : Prop :=
  (∀ b ∈ l, LineBlock b) → Ordered π l

/-- Transport precisely the order comparisons needed by the proof.
No choice of a supercuspidal central character is needed. -/
theorem lineOrder_twist (π : Fˣ) (l : List (ABlock F)) (h : Ordered π l)
    (ν : ContinuousQuasiChar F) : LineOrder π (l.map fun b => b.twist ν) := by
  intro hl
  have hs : ∀ b ∈ l, ∃ ω, b.Scalar ω := by
    intro b hb
    have ht := hl _ (List.mem_map_of_mem (f := fun b => b.twist ν) hb)
    cases b with
    | line χ m => exact ⟨χ^(m+1),rfl⟩
    | two => exact ht.elim
    | three => exact ht.elim
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_get.mpr
  intro i j hij
  obtain ⟨ω,hi⟩ := hs _ (List.get_mem l i)
  obtain ⟨η,hj⟩ := hs _ (List.get_mem l j)
  rw [hi.exponent_twist, hj.exponent_twist]
  exact sub_le_sub_right (List.pairwise_iff_get.mp h i j hij) _

/-- Local standard factors on every ordered standard quotient of GL₃.
The polynomial and monomial calculation includes all complex s. -/
theorem quotient_factors (π : Fˣ) (hπ : ord F (π : F) = 1) (l : List (ABlock F))
    (ho : LineOrder π l) (a : IrrClass F) (ha : a.Admissible) (hq : QuotientOf l a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    a.standardL s = ((l : Multiset (ABlock F)).map (ABlock.standardL π s)).prod ∧
    a.standardEpsilon ψ s =
      ((l : Multiset (ABlock F)).map (ABlock.standardEpsilon π ψ s)).prod := by
  obtain ⟨hL,hε⟩ := standard_class a ha ψ s
  rw [hL,hε]
  cases hq with
  | super b =>
    obtain ⟨A,rfl⟩ := RankThree.Auto.cls_surjective b
    rw [ofSuper_cls,actual_cls]
    simp only [Multiset.coe_singleton,Multiset.map_singleton,Multiset.prod_singleton,
      ABlock.standardL,ABlock.standardEpsilon]
    exact standard_super_three A ψ s
  | steinberg h χ =>
    rw [st_three h χ π hπ]
    simp [specialFactor_L,special_eps_value,ABlock.standardL,ABlock.standardEpsilon]
  | borel h =>
    have ho := ho (by simp [LineBlock])
    rw [three_lines π hπ ho h]
    simp [Factor.L_product,Factor.product_eps,line_L_zero,line_eps_zero,
      ABlock.standardL,ABlock.standardEpsilon,mul_assoc]
  | twoFirst A h =>
    have hi := induction21 π hπ _ A.rep (.inl ⟨A,⟨.refl _⟩⟩) _ h ψ s
    rw [hi.eq (point_ne _) (unlinked_super A _).1]
    obtain ⟨hl,he⟩ := standard_super_two A ψ s
    simp [Factor.L_product,Factor.product_eps,line_L_zero,line_eps_zero,
      ABlock.standardL,ABlock.standardEpsilon,hl,he]
  | twoLast A h =>
    have hi := induction12 π hπ _ A.rep (.inl ⟨A,⟨.refl _⟩⟩) _ h ψ s
    rw [hi.eq (point_ne _) (unlinked_super A _).2]
    obtain ⟨hl,he⟩ := standard_super_two A ψ s
    simp [Factor.L_product,Factor.product_eps,line_L_zero,line_eps_zero,
      ABlock.standardL,ABlock.standardEpsilon,hl,he,mul_comm]
  | stFirst h =>
    have ho := ho (by simp [LineBlock])
    rw [st_first π hπ _ _ _ h (ordered_norm ho)]
    simp [Factor.L_product,Factor.product_eps,line_L_zero,line_eps_zero,
      specialFactor_L,special_eps_value,ABlock.standardL,ABlock.standardEpsilon]
  | stLast h =>
    have ho := ho (by simp [LineBlock])
    rw [st_last π hπ _ _ _ h (ordered_norm ho)]
    simp [Factor.L_product,Factor.product_eps,line_L_zero,line_eps_zero,
      specialFactor_L,special_eps_value,ABlock.standardL,ABlock.standardEpsilon,mul_comm]

theorem jacquet (π : Fˣ) (hπ : ord F (π : F) = 1) (l : List (ABlock F))
    (ho : Ordered π l) (a : IrrClass F) (ha : a.Admissible) (hq : QuotientOf l a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    a.standardL s = ((l : Multiset (ABlock F)).map (ABlock.standardL π s)).prod ∧
    a.standardEpsilon ψ s =
      ((l : Multiset (ABlock F)).map (ABlock.standardEpsilon π ψ s)).prod :=
  quotient_factors π hπ l (fun _ => ho) a ha hq ψ s

theorem J_factors (d : AData F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (J F d).standardL s = (d.val.map (ABlock.standardL π s)).prod ∧
    (J F d).standardEpsilon ψ s = (d.val.map (ABlock.standardEpsilon π ψ s)).prod := by
  obtain ⟨l,hl,ho,hq⟩ := quotient_spec π hπ d
  rw [← hl]
  exact LocalStandard.jacquet π hπ l ho _ (J F d).admissible hq ψ s

theorem J_twisted_factors (d : AData F) (ν : ContinuousQuasiChar F)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    (J F (d.twist ν)).standardL s =
      (d.val.map fun b : ABlock F => ABlock.standardL π s (b.twist ν)).prod ∧
    (J F (d.twist ν)).standardEpsilon ψ s =
      (d.val.map fun b : ABlock F => ABlock.standardEpsilon π ψ s (b.twist ν)).prod := by
  have h := LocalStandard.J_factors (d.twist ν) π hπ ψ s
  simpa only [AData.twist,ABlock.twist,Blocks.map,Multiset.map_map,Function.comp_def] using h

/-- Actual determinant twist of the quotient. The proof transports the
surjection and the needed order comparisons directly. -/
theorem J_common_twist (d : AData F) (ν : ContinuousQuasiChar F)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    ((J F d).twist ν).standardL s =
      (d.val.map fun b : ABlock F => ABlock.standardL π s (b.twist ν)).prod ∧
    ((J F d).twist ν).standardEpsilon ψ s =
      (d.val.map fun b : ABlock F => ABlock.standardEpsilon π ψ s (b.twist ν)).prod := by
  obtain ⟨l,hl,ho,hq⟩ := quotient_spec π hπ d
  have h := quotient_factors π hπ _ (lineOrder_twist π l ho ν) _ (IrrClass.admissible _)
    (hq.twist ν) ψ s
  rw [← hl]
  simpa only [← Multiset.map_coe,Multiset.map_map,Function.comp_def] using h

end
end GL3LLC.Full.LocalStandard

#print axioms GL3LLC.Full.LocalStandard.J_factors
#print axioms GL3LLC.Full.LocalStandard.J_common_twist

