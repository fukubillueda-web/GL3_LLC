import GL3LLC.AbsoluteSegment
import GL3LLC.BlockMonodromy
import GL3LLC.DeterminantLine

/-!
# The determinant and Steinberg examples

Evaluate normalized induction duality at the constant function in
the opposite principal series. This gives a quotient on the actual
complex line. Decreasing order and quotient uniqueness give the
claimed correspondence, with the two monodromy operators distinguished.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Zelevinsky (1980), §1.1, Proposition (d), p. 170 for the partition
(1,1,1). We only retain the injection into the algebraic dual and
invariance under the simultaneous group action. -/
axiom principal_duality (χ η ξ : ContinuousQuasiChar F) :
    ∃ T : indSpace borel (chars χ⁻¹ η⁻¹ ξ⁻¹) →ₗ[ℂ] indSpace borel (chars χ η ξ) →ₗ[ℂ] ℂ,
      Function.Injective T ∧
      ∀ (g : Group3 F) f h,
        T (indRep borel (chars χ⁻¹ η⁻¹ ξ⁻¹) g f) (indRep borel (chars χ η ξ) g h) = T f h

theorem trivial_quotient (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IndQuotient borel (chars (absolute F) 1 (absolute F)⁻¹)
      (detLine (1 : ContinuousQuasiChar F)).cls := by
  have h := principal_duality (absolute F) 1 (absolute F)⁻¹
  rw [show (1 : ContinuousQuasiChar F)⁻¹ = 1 by ext; simp,
    show ((absolute F)⁻¹)⁻¹ = absolute F by ext; simp] at h
  obtain ⟨T,hT,hi⟩ := h
  have hq : T (constantSection F) ≠ 0 := fun e =>
    constantSection_ne F (hT (e.trans (map_zero T).symm))
  refine ⟨detLine 1,rfl,T (constantSection F),LinearMap.surjective_iff_ne_zero.mpr hq,?_⟩
  intro g f
  have hgf := hi g (constantSection F) f
  rw [constantSection_fixed] at hgf
  rw [detLine_apply,show ((1 : ContinuousQuasiChar F) (Matrix.GeneralLinearGroup.det g) : ℂ)
    = 1 from rfl,one_mul]
  exact hgf

theorem determinant_quotient (χ : ContinuousQuasiChar F) :
    QuotientOf [.line (χ * absolute F) 0,.line χ 0,.line (χ * (absolute F)⁻¹) 0] (detLine χ).cls := by
  have h := (QuotientOf.borel (trivial_quotient F)).twist χ
  rw [detLine_twist] at h
  change QuotientOf [.line (absolute F * χ) 0,.line (1 * χ) 0,.line ((absolute F)⁻¹ * χ) 0] _ at h
  rwa [show (1 : ContinuousQuasiChar F) * χ = χ by ext; simp,
    show absolute F * χ = χ * absolute F by ext; simp [mul_comm],
    show (absolute F)⁻¹ * χ = χ * (absolute F)⁻¹ by ext; simp [mul_comm]] at h

theorem ordered_determinant (χ : ContinuousQuasiChar F) (π : Fˣ) (hπ : ord F (π : F) = 1) :
    Ordered π [.line (χ * absolute F) 0,.line χ 0,.line (χ * (absolute F)⁻¹) 0] := by
  have h := (ordered_absolute F π hπ).twist ABlock.exists_scalar χ
  change Ordered π [.line (absolute F * χ) 0,.line (1 * χ) 0,.line ((absolute F)⁻¹ * χ) 0] at h
  rwa [show (1 : ContinuousQuasiChar F) * χ = χ by ext; simp,
    show absolute F * χ = χ * absolute F by ext; simp [mul_comm],
    show (absolute F)⁻¹ * χ = χ * (absolute F)⁻¹ by ext; simp [mul_comm]] at h

theorem LL_determinant (χ : ContinuousQuasiChar F) (d : WD₃ F)
    (hd : (blocks F d).val =
      {Block.line (χ * (absolute F)⁻¹) 0, Block.line χ 0, Block.line (χ * absolute F) 0}) :
    LL F d = (detLine χ).cls := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  refine (quotient_iff π hπ (matchData F (blocks F d)) _ ?_
    (ordered_determinant χ π hπ) _).mp (determinant_quotient χ)
  rw [matchData_val,hd]
  change ({Block.line (χ * absolute F) 0, Block.line χ 0, Block.line (χ * (absolute F)⁻¹) 0}
    : Multiset (ABlock F)) = {Block.line (χ * (absolute F)⁻¹) 0, Block.line χ 0,
      Block.line (χ * absolute F) 0}
  exact Multiset.coe_eq_coe.mpr (List.reverse_perm
    ([Block.line (χ * (absolute F)⁻¹) 0,Block.line χ 0,
      Block.line (χ * absolute F) 0] : List (ABlock F)))

theorem LL_steinberg (χ : ContinuousQuasiChar F) (d : WD₃ F)
    (hd : (blocks F d).val = {Block.line χ 2}) :
    ∃ a : IrrClass F, IsSteinberg a ∧ LL F d = a.twist χ := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  have hq : QuotientOf [.line χ 2] (LL F d) := by
    refine (quotient_iff π hπ (matchData F (blocks F d)) _ ?_ (by simp [Ordered]) _).mpr rfl
    rw [matchData_val,hd,Multiset.map_singleton]
    rfl
  generalize LL F d = r at *
  cases hq with
  | steinberg h => exact ⟨_,h,rfl⟩

/-- The three rank-one blocks in the order of the example. -/
def determinantParameter (χ : ContinuousQuasiChar F) : WD₃ F :=
  (blocks F).symm ⟨{Block.line (χ * (absolute F)⁻¹) 0, Block.line χ 0,
    Block.line (χ * absolute F) 0}, rfl⟩

theorem blocks_determinant (χ : ContinuousQuasiChar F) :
    (blocks F (determinantParameter χ)).val =
      {Block.line (χ * (absolute F)⁻¹) 0, Block.line χ 0, Block.line (χ * absolute F) 0} := by
  rw [determinantParameter, Equiv.apply_symm_apply]

theorem determinant_zero (χ : ContinuousQuasiChar F) (D : Parameter F) (hd : D.dim = 3)
    (h : (⟨D.cls,hd⟩ : WD₃ F) = determinantParameter χ) : D.N = 0 := by
  apply N_zero_of_blocks_three_lines D hd (χ * (absolute F)⁻¹) χ (χ * absolute F)
  rw [h,blocks_determinant]

/-- The remark following the full correspondence, including the
one-dimensional quotient, the flag-function Steinberg twist and
the distinction by monodromy. -/
theorem determinant_and_steinberg (χ : ContinuousQuasiChar F) :
    let s : WD₃ F := ⟨(special χ 2).cls,special_dim χ 2⟩
    (∀ (D : Parameter F) (hd : D.dim = 3),
      (⟨D.cls,hd⟩ : WD₃ F) = determinantParameter χ → D.N = 0) ∧
    (special χ 2).N ≠ 0 ∧
    LL F (determinantParameter χ) = (detLine χ).cls ∧
    (∃ A : Irr F, Nonempty (Representation.Equiv (Steinberg.rep F 3) A.rep) ∧
      LL F s = A.cls.twist χ) ∧ LL F s ≠ (detLine χ).cls := by
  have hs := blocks_special χ
  have hn := N_ne_zero_of_blocks_special (special χ 2) (special_dim χ 2) χ hs
  have he := LL_determinant χ _ (blocks_determinant χ)
  obtain ⟨a,⟨A,rfl,hA⟩,ha⟩ := LL_steinberg χ _ hs
  refine ⟨determinant_zero χ,hn,he,⟨A,hA,ha⟩,?_⟩
  intro h
  exact hn (determinant_zero χ _ (special_dim χ 2) ((LL F).injective (h.trans he.symm)))

end
end GL3LLC.Full
