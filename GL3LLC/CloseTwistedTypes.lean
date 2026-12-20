import GL3LLC.CloseAutomorphicTransport
import GL3LLC.VectorInductionTwist

/-!
# Transport of inducing representations at arbitrary central values

Undo the uniformizer normalization by the corresponding unramified
determinant twists. These twists act trivially on each positive layer.
The two normalizer representations still act on the same vector space,
and their operators agree at all paired shifts, including the scalar
generators.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open RankThree FiniteIrreducible VectorInduction IwahoriNormalizer IwahoriUnits
open Section17Supercuspidal CubicResidueData

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)

/-- The regularity and induction assertions on one side of the comparison. -/
structure RegularInducingType (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ)
    (a : AutoClass F) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Λ : Representation ℂ (K F) V) : Prop where
  irr : Λ.IsIrreducible
  dim : Module.finrank ℂ V = (residueCard F - 1)^2 * residueCard F ^ (m-1)
  induced : ∀ R : Auto F, R.cls = a → IsInduced (K F) Λ R.rep
  deep : ∀ g : K F, g.val ∈ U F ((m:ℤ)+1) (by omega) → ∀ v, Λ g v = v
  regular : ∃ (hm : 0 < m) (θ : FiniteAddChar (ResidueField F)), θ ≠ 1 ∧
    ∃ (d : Coeff F) (v : V), v ≠ 0 ∧ ∀ g : U F (m:ℤ) (by omega),
      Λ ⟨g.val,U_le_K F _ _ g.property⟩ v =
        (gradedChar π hπ (m:ℤ) (by omega) θ d g : ℂ) • v

/-- The inducing actions can be realized on a common finite-dimensional
space with equal values on the entire relation of paired shifts. -/
def TypeTransfer (m : ℕ) (a : AutoClass F) (b : AutoClass L) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (Λ : Representation ℂ (K F) V) (Λ' : Representation ℂ (K L) V),
    RegularInducingType C.leftUnit C.ord_leftUnit m a Λ ∧
    RegularInducingType C.rightUnit C.ord_rightUnit m b Λ' ∧
    ∀ g k, C.Paired g k → ∀ v : V, Λ' k v = Λ g v

private theorem twistType_positive {V : Type} [AddCommGroup V] [Module ℂ V]
    (Λ : Representation ℂ (K F) V) (μ : ContinuousQuasiChar F)
    (hμ : ∀ u ∈ unitGroup F, μ u = 1)
    {r : ℤ} {hr : 0 < r} (g : K F) (hg : g.val ∈ U F r hr) (v : V) :
    twistType (K F) Λ μ g v = Λ g v := by
  have hd : Matrix.GeneralLinearGroup.det g.val ∈ unitGroup F := by
    rw [mem_unitGroup_iff_ord_eq_zero]
    exact ((mem_I F g.val).mp (U_le_I F r hr hg)).det_order
  rw [twistType_apply, hμ _ hd, Units.val_one, one_smul]

theorem twisted_inducing_type [CharP (ResidueField F) 3]
    (π : Fˣ) (hπ : ord F (π:F) = 1) (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
    (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)
    (A : Irrep (Kbar π m)) (hr : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls)
    (hi : IsSupercuspidal (rep (K F) (inflate π m A)))
    (μ : ContinuousQuasiChar F) (hμ : ∀ u ∈ unitGroup F, μ u = 1) :
    RegularInducingType π hπ m ((compactAuto A hi).cls.twist μ)
      (twistType (K F) (inflate π m A) μ) := by
  refine ⟨twistType_irreducible _ _ _ (inflate_irr π m A),
    regular_dimension π hπ m hm hp θ ht ⟨A.cls,hr⟩, ?_, ?_, hm,θ,ht,?_⟩
  · intro R hR
    rw [← Auto.cls_twist] at hR
    obtain ⟨i⟩ := (Auto.cls_eq_iff _ _).mp hR
    exact (isInduced_iff_equiv _).mpr ⟨i.trans (twist_equiv (K F) (inflate π m A) μ)⟩
  · intro g hg v
    rw [twistType_positive _ _ hμ g hg,inflate_deep π m hm A g hg]
  · obtain ⟨d,v,hv,he⟩ := (regular_vector_iff π hπ m hm θ A).mp hr
    refine ⟨d,v,hv,fun g => ?_⟩
    rw [twistType_positive _ _ hμ _ g.property,he g]

variable (m : ℕ) (hlim : m < 3*n)

theorem paired_twisted_action (A : Irrep (Kbar C.leftUnit m))
    (μ : ContinuousQuasiChar F) (η : ContinuousQuasiChar L) (hc : C.Compatible μ η)
    {g : K F} {k : K L} (h : C.Paired g k) (v : A.space) :
    twistType (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η k v =
      twistType (K F) (inflate C.leftUnit m A) μ g v := by
  rw [twistType_apply, twistType_apply, C.paired_action m hlim A h v, hc _ _ h.det]
  rfl

variable [CharP (ResidueField F) 3] [CharP (ResidueField L) 3] (hp : ¬ 3 ∣ m)

include hp in
theorem twisted_type_transfer (hm : 0 < m)
    (θ : FiniteAddChar (ResidueField F)) (θ' : FiniteAddChar (ResidueField L))
    (ht : θ ≠ 1) (ht' : θ' ≠ 1)
    (A : Irrep (Kbar C.leftUnit m))
    (hi : IsSupercuspidal (rep (K F) (inflate C.leftUnit m A)))
    (hi' : IsSupercuspidal (rep (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A))))
    (hr : Regular (Hbar C.leftUnit m hm) (regularChars C.leftUnit C.ord_leftUnit m hm θ) A.cls)
    (hr' : Regular (Hbar C.rightUnit m hm) (regularChars C.rightUnit C.ord_rightUnit m hm θ')
      (push (C.barEquiv m hlim) A).cls)
    (μ : ContinuousQuasiChar F) (η : ContinuousQuasiChar L)
    (hμ : ∀ u ∈ unitGroup F, μ u = 1) (hη : ∀ u ∈ unitGroup L, η u = 1)
    (hc : C.Compatible μ η) :
    C.TypeTransfer m ((compactAuto A hi).cls.twist μ)
      ((compactAuto (push (C.barEquiv m hlim) A) hi').cls.twist η) := by
  refine ⟨A.space, inferInstance, inferInstance, inferInstance,
    twistType (K F) (inflate C.leftUnit m A) μ,
    twistType (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η, ?_, ?_, ?_⟩
  · exact twisted_inducing_type _ _ m hm hp θ ht A hr hi μ hμ
  · exact twisted_inducing_type _ _ m hm hp θ' ht' _ hr' hi' η hη
  · exact fun _ _ h => C.paired_twisted_action m hlim A μ η hc h

include hp hlim in
/-- The finite comparison with inducing actions on both sides, for
arbitrary central values on the marked uniformizers. -/
theorem finite_type_transport (a : AutoClass F) (ha : a.swan = m) :
    ∃ b : AutoClass L, b.swan = m ∧ C.AutoFactors a b ∧ C.TypeTransfer m a b := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hp (by simp [h])
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  obtain ⟨φ,hφ⟩ := exists_conductor_neg_one L
  have ht := basePsi_ne_one F ψ hψ
  have ht' := basePsi_ne_one L φ hφ
  let e := C.normalizedInductionEquiv m hlim hm _ _ ht ht' hp
  have he := C.normalized_factors m hlim hm hp _ _ ht ht'
  obtain ⟨x,μ,η,hμ,hη,hc,hx,hs,hf⟩ := C.unnormalize (by omega) m hp e he a ha
  refine ⟨_,hs,hf,?_⟩
  obtain ⟨A,hi,hi',hA,hB,hr,hr'⟩ := C.realize_normalized m hlim hm _ _ ht ht' hp x
  change (e x).val = _ at hB
  rw [hx,hA,hB]
  exact C.twisted_type_transfer m hlim hp hm _ _ ht ht' A hi hi' hr hr' μ η hμ hη hc

end GL3LLC.CloseFields.Proximity
