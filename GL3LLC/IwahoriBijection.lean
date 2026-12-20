import GL3LLC.IwahoriDescent
import GL3LLC.IwahoriBlockCount
import GL3LLC.RankThreePrime
import GL3LLC.NormalizedAdditiveExistence

/-!
# The regular compact-induction bijection and the automorphic count

For a positive Swan exponent prime to three, the map on actual
isomorphism classes is induced by inflation followed by compact
induction. Uniqueness identifies an arbitrary regular inducing class
with the one obtained from an adapted simple type. This forces the
same dimension for every regular block and evaluates the count.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet RankThree VectorInduction FiniteIrreducible CubicResidueData

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π:F) = 1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)

theorem out_regular (c : RegularClass π hπ m hm θ) :
    Regular (Hbar π m hm) (regularChars π hπ m hm θ) c.val.out.cls := by
  rw [Irrep.cls,Quotient.out_eq]
  exact c.property

def inducedAuto (c : RegularClass π hπ m hm θ) : Auto F where
  space := space (K F) (inflate π m c.val.out)
  rep := rep (K F) (inflate π m c.val.out)
  superc := regular_supercuspidal π hπ m hm hp θ ht _ (out_regular π hπ m hm θ c)

/-- The scalar acts trivially on every realization of the induced class. -/
theorem inducedAuto_scalar (c : RegularClass π hπ m hm θ) (A : Auto F)
    (he : A.cls = (inducedAuto π hπ m hm hp θ ht c).cls) (v : A.space) :
    A.rep (scalars F π) v = v := by
  obtain ⟨e⟩ := (Auto.cls_eq_iff _ _).mp he
  apply e.toLinearEquiv.injective
  exact (e.toIntertwiningMap.isIntertwining _ _ _ _).trans
    (induction_scalar π m c.val.out (e.toLinearEquiv v))

def regularInduction (c : RegularClass π hπ m hm θ) : NormalizedAuto π m := by
  let A := inducedAuto π hπ m hm hp θ ht c
  refine ⟨A.cls,?_,inducedAuto_scalar π hπ m hm hp θ ht c⟩
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  rw [A.swan_cls ψ hψ]
  refine induction_swan π hπ m hm c.val.out ψ hψ ?_ A.superc
  rw [regularChars_eq π hπ m hm θ ht _ (basePsi_ne_one F ψ hψ)]
  exact out_regular π hπ m hm θ c

theorem regularInduction_injective :
    Function.Injective (regularInduction π hπ m hm hp θ ht) := by
  intro c d h
  obtain ⟨e⟩ := (Auto.cls_eq_iff (inducedAuto π hπ m hm hp θ ht c)
    (inducedAuto π hπ m hm hp θ ht d)).mp (congrArg Subtype.val h)
  apply Subtype.ext
  have he := induction_injective π hπ m hm hp θ ht c.val.out d.val.out
    (out_regular π hπ m hm θ c) e
  simpa only [Irrep.cls,Quotient.out_eq] using he

/-- The exact graph on arbitrary representatives on the two sides. -/
theorem regularInduction_iff (c : RegularClass π hπ m hm θ) (a : NormalizedAuto π m)
    (T : Irrep (Kbar π m)) (htc : T.cls = c.val) (A : Auto F) (haa : A.cls = a.val) :
    regularInduction π hπ m hm hp θ ht c = a ↔
      IsInduced (K F) (inflate π m T) A.rep := by
  have heq (b : NormalizedAuto π m) : b = a ↔ b.val = a.val :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [isInduced_iff_equiv,heq,← haa,eq_comm]
  change A.cls = (inducedAuto π hπ m hm hp θ ht c).cls ↔ _
  rw [Auto.cls_eq_iff]
  obtain ⟨t⟩ := induction_congr π m c.val.out T ((Quotient.out_eq _).trans htc.symm)
  exact ⟨fun ⟨e⟩ => ⟨e.trans t⟩,fun ⟨e⟩ => ⟨e.trans t.symm⟩⟩

variable [CharP (ResidueField F) 3]

theorem regularInduction_fiber (a : NormalizedAuto π m) :
    ∃ c, regularInduction π hπ m hm hp θ ht c = a ∧
      c.val.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  obtain ⟨A,hA⟩ := Auto.cls_surjective a.val
  have hsw := a.property.1
  rw [← hA,A.swan_cls ψ hψ] at hsw
  obtain ⟨T,hreg,hd,hi⟩ := exists_regular_type π hπ m hm hp ψ hψ (ringChar.eq _ 3)
    A.rep A.superc hsw (a.property.2 A hA)
  rw [regularChars_eq π hπ m hm θ ht _ (basePsi_ne_one F ψ hψ)] at hreg
  let c : RegularClass π hπ m hm θ := ⟨T.cls,hreg⟩
  exact ⟨c,(regularInduction_iff π hπ m hm hp θ ht c a T rfl A hA).mpr hi,hd⟩

/-- Compact induction gives the claimed bijection of isomorphism classes. -/
def regularEquiv : RegularClass π hπ m hm θ ≃ NormalizedAuto π m :=
  Equiv.ofBijective (regularInduction π hπ m hm hp θ ht)
    ⟨regularInduction_injective π hπ m hm hp θ ht,fun a =>
      let ⟨c,hc,_⟩ := regularInduction_fiber π hπ m hm hp θ ht a
      ⟨c,hc⟩⟩

include hp ht in
theorem regular_dimension (c : RegularClass π hπ m hm θ) :
    c.val.dim = (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨d,h,hd⟩ := regularInduction_fiber π hπ m hm hp θ ht
    (regularInduction π hπ m hm hp θ ht c)
  rwa [regularInduction_injective π hπ m hm hp θ ht h] at hd

include hp ht in
theorem regular_card :
    Nat.card (RegularClass π hπ m hm θ) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) :=
  card_regularClass π hπ m hm θ ht (regular_dimension π hπ m hm hp θ ht)

include hπ hm hp in
theorem automorphic_normalized_count :
    Nat.card (NormalizedAuto π m) = 3 * (residueCard F - 1)^2 * residueCard F ^ (m-1) := by
  obtain ⟨ψ,hψ⟩ := exists_conductor_neg_one F
  let θ := basePsi F ψ hψ
  have ht : θ ≠ 1 := basePsi_ne_one F ψ hψ
  rw [← Nat.card_congr (regularEquiv π hπ m hm hp θ ht),regular_card π hπ m hm hp θ ht]

end
end GL3LLC.IwahoriNormalizer
