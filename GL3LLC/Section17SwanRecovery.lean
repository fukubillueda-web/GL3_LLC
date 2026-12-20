import GL3LLC.ConcreteSection17Certificates

/-!
# Swan recovery from the epsilon exponent

The matching relation contains equality of all character-twisted epsilon
factors, while the manuscript's equation `eq:epsilon-exponent` identifies the
power of the residue cardinality with the Swan conductor.  This file isolates
the small logical bridge between those two statements.  The observable and
its injective exponent code are explicit fields: no representation-theoretic
or local-constant theorem is hidden here.
-/

namespace GL3LLC

universe u v w

structure EpsilonExponentSwanInput
    (A : Type u) (G : Type v) (C : Type w)
    (swA : A → Nat) (swG : G → Nat)
    (R : A → G → Prop) where
  code : Nat → C
  code_injective : Function.Injective code
  automorphic_observable : A → C
  weil_observable : G → C
  automorphic_code : ∀ a, automorphic_observable a = code (swA a)
  weil_code : ∀ g, weil_observable g = code (swG g)
  matching_observable : ∀ {a g}, R a g →
    automorphic_observable a = weil_observable g

theorem swan_eq_of_epsilon_exponent
    {A : Type u} {G : Type v} {C : Type w}
    {swA : A → Nat} {swG : G → Nat} {R : A → G → Prop}
    (D : EpsilonExponentSwanInput A G C swA swG R)
    {a : A} {g : G} (hmatch : R a g) :
    swG g = swA a := by
  apply D.code_injective
  calc
    D.code (swG g) = D.weil_observable g := (D.weil_code g).symm
    _ = D.automorphic_observable a :=
      (D.matching_observable hmatch).symm
    _ = D.code (swA a) := D.automorphic_code a

/-! The concrete Section 17 adapter.  The carrier/counting fields remain
explicit; only the Swan-preservation field is derived from the exponent
observable. -/

structure ConcreteSection17NormalizedCountCoreData
    (F : Type u) (W : Type v) [Monoid F] where
  autoFinite : ∀ m : Nat,
    Fintype {π : SupercuspidalGL3 F // π.swanConductor = m}
  weilFinite : ∀ m : Nat,
    Fintype {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  left_exists : ∀ (m : Nat) (π : SupercuspidalGL3 F),
    π.swanConductor = m →
      ∃ σ : IrreducibleWeil3 F W,
        σ.swanConductor = m ∧ GL3Matching π σ
  normalized_cardinality : ∀ m : Nat,
    Fintype.card {π : SupercuspidalGL3 F // π.swanConductor = m} =
      Fintype.card {σ : IrreducibleWeil3 F W // σ.swanConductor = m}
  exponent : EpsilonExponentSwanInput
    (SupercuspidalGL3 F) (IrreducibleWeil3 F W) ℂ
    (fun π => π.swanConductor) (fun σ => σ.swanConductor) GL3Matching

noncomputable def ConcreteSection17NormalizedCountCoreData.toNormalizedCountData
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountCoreData F W) :
    ConcreteSection17NormalizedCountData F W :=
  { autoFinite := D.autoFinite
    weilFinite := D.weilFinite
    left_exists := D.left_exists
    normalized_cardinality := D.normalized_cardinality
    matching_swan_preserved := by
      intro π σ hmatch
      exact swan_eq_of_epsilon_exponent D.exponent hmatch }

theorem ConcreteSection17NormalizedCountCoreData.matching_swan_preserved
    {F : Type u} {W : Type v} [Monoid F]
    (D : ConcreteSection17NormalizedCountCoreData F W)
    (π : SupercuspidalGL3 F) (σ : IrreducibleWeil3 F W)
    (hmatch : GL3Matching π σ) :
    σ.swanConductor = π.swanConductor := by
  exact swan_eq_of_epsilon_exponent D.exponent hmatch

end GL3LLC
