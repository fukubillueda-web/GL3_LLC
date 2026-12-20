import GL3LLC.SegmentData

/-!
# Ordering the automorphic segments

The exponent is read from the absolute value of the scalar character
at a uniformizer. A simultaneous determinant twist translates all the
exponents by the same amount, so it preserves the Langlands order,
including ties.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace ABlock

/-- The scalar character of the essentially square-integrable block.
For a character block the exponents in the defining segment sum to zero. -/
def Scalar (b : ABlock F) (ω : ContinuousQuasiChar F) : Prop :=
  match b with
  | .line χ m => ω = χ ^ (m + 1)
  | .two r => r.Scalar ω
  | .three r => r.Scalar ω

variable {b : ABlock F} {ω ω' : ContinuousQuasiChar F}

theorem Scalar.unique (h : b.Scalar ω) (h' : b.Scalar ω') : ω = ω' := by
  cases b with
  | line χ m => exact Eq.trans h (Eq.symm h')
  | two r =>
    obtain ⟨A, rfl⟩ := RankTwo.Auto.cls_surjective r
    letI := PlaneEigenvector.nontrivial_of_irreducible A.rep A.superc.irreducible
    obtain ⟨v, hv⟩ := exists_ne (0 : A.space)
    change A.Scalar ω at h
    change A.Scalar ω' at h'
    apply ContinuousMonoidHom.ext
    intro t
    apply Units.ext
    apply smul_left_injective ℂ hv
    exact (h t v).symm.trans (h' t v)
  | three r => exact RankThree.AutoClass.scalar_unique (a := r) h h'

theorem Scalar.twist (h : b.Scalar ω) (ν : ContinuousQuasiChar F) :
    (b.twist ν).Scalar (ω * ν ^ b.dim) := by
  cases b with
  | line χ m =>
    change ω = χ ^ (m + 1) at h
    change ω * ν ^ (m + 1) = (χ * ν) ^ (m + 1)
    rw [h, mul_pow]
  | two r => exact RankTwo.AutoClass.scalar_twist (a := r) h ν
  | three r => exact RankThree.AutoClass.scalar_twist (a := r) h ν

open Classical in
def omega (b : ABlock F) : ContinuousQuasiChar F :=
  if h : ∃ ω, b.Scalar ω then h.choose else 1

theorem Scalar.omega_eq (h : b.Scalar ω) : b.omega = ω := by
  have hex : ∃ ω, b.Scalar ω := ⟨ω, h⟩
  rw [omega, dif_pos hex]
  exact hex.choose_spec.unique h

def exponent (b : ABlock F) (π : Fˣ) : ℝ :=
  -Real.log ‖(b.omega π : ℂ)‖ / ((b.dim : ℝ) * Real.log (residueCard F : ℝ))

theorem Scalar.exponent_twist (h : b.Scalar ω) (π : Fˣ) (ν : ContinuousQuasiChar F) :
    (b.twist ν).exponent π =
      b.exponent π - Real.log ‖(ν π : ℂ)‖ / Real.log (residueCard F : ℝ) := by
  have hd : (b.twist ν).dim = b.dim := Block.dim_map _ _ _ _
  have hpos : (b.dim : ℝ) ≠ 0 := by exact_mod_cast b.pos.ne'
  have he : ((ω * ν ^ b.dim) π : ℂ) = (ω π : ℂ) * (ν π : ℂ) ^ b.dim := by
    simp [ContinuousMonoidHom.pow_apply]
  rw [exponent, exponent, (h.twist ν).omega_eq, h.omega_eq, hd, he, norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr (ω π).ne_zero)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (ν π).ne_zero)), Real.log_pow]
  rw [neg_add, add_div, neg_div, neg_div, ← div_div, ← div_div,
    mul_div_cancel_left₀ _ hpos]
  ring

end ABlock

/-- Segments in decreasing order of exponent. -/
def Ordered (π : Fˣ) (l : List (ABlock F)) : Prop :=
  l.Pairwise (fun a b => a.exponent π ≥ b.exponent π)

theorem Ordered.twist {π : Fˣ} {l : List (ABlock F)} (h : Ordered π l)
    (hex : ∀ b : ABlock F, ∃ ω, b.Scalar ω) (ν : ContinuousQuasiChar F) :
    Ordered π (l.map (fun b => b.twist ν)) := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ h
  intro a b hab
  obtain ⟨ω, ha⟩ := hex a
  obtain ⟨η, hb⟩ := hex b
  rw [ha.exponent_twist, hb.exponent_twist]
  exact sub_le_sub_right hab _

theorem exists_ordered (π : Fˣ) (s : Multiset (ABlock F)) :
    ∃ l : List (ABlock F), (l : Multiset (ABlock F)) = s ∧ Ordered π l := by
  classical
  let r := fun a b : ABlock F => a.exponent π ≥ b.exponent π
  letI : Std.Total r := ⟨fun a b => le_total _ _⟩
  letI : IsTrans (ABlock F) r := ⟨fun _ _ _ hab hbc => le_trans hbc hab⟩
  exact ⟨s.toList.insertionSort r,
    (Multiset.coe_eq_coe.mpr (List.perm_insertionSort r s.toList)).trans s.coe_toList,
    List.pairwise_insertionSort r s.toList⟩

end
end GL3LLC.Full
