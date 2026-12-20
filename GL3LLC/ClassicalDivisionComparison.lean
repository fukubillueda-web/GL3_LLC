import GL3LLC.NormalizedWeilImage
import Mathlib.Algebra.Central.Defs

/-!
# The classical numerical theorem and the division-algebra comparison

Koch's numerical result in mixed characteristic is used in its rank-three
form as stated by Henniart, §4.5, p. 56. We compare the two sides through
the representations of the multiplicative group of a central division
algebra. No correspondence between Galois and automorphic representations
is assumed here.

H. Koch, On the local Langlands conjecture, Séminaire de théorie des
nombres de Grenoble 8 (1979–80), V.3–V.5, Theorem 2.
https://www.numdam.org/item/STNG_1979-1980__8__A5_0.pdf
G. Henniart, La conjecture de Langlands locale pour GL(3), Mémoires SMF
11–12 (1983), §§2.4–2.8, 4.2–4.5 and Proposition 5.1(a).
https://www.numdam.org/item/10.24033/msmf.295.pdf
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil CategoryTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A central division algebra of index three, with the finite-dimensional topology. -/
structure Division (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  D : Type
  [ring : DivisionRing D]
  [alg : Algebra F D]
  [central : Algebra.IsCentral F D]
  [finite : Module.Finite F D]
  [topology : TopologicalSpace D]
  [isRing : IsTopologicalRing D]
  [moduleTopology : IsModuleTopology F D]
  dim : Module.finrank F D = 9

attribute [instance] Division.ring Division.alg Division.central Division.finite
  Division.topology Division.isRing Division.moduleTopology

/-- Classical cyclic algebra construction in Koch, p. V.3, for n = 3. -/
axiom division_exists : Nonempty (Division F)

variable {F}

/-- Henniart's P⁰(3) before taking equivalence classes. -/
structure Division.Cuspidal (B : Division F) where
  rep : FDRep ℂ B.Dˣ
  smooth : ∀ v : rep, IsOpen {g : B.Dˣ | rep.ρ g v = v}
  irr : Representation.IsIrreducible rep.ρ
  dim : 1 < Module.finrank ℂ rep

namespace Division

variable (B : Division F)

instance setoid : Setoid B.Cuspidal where
  r X Y := Nonempty (X.rep ≅ Y.rep)
  iseqv := {
    refl := fun X => ⟨Iso.refl X.rep⟩
    symm := fun ⟨i⟩ => ⟨i.symm⟩
    trans := fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩ }

abbrev Classes := Quotient (setoid B)

def cls (X : B.Cuspidal) : B.Classes := Quotient.mk _ X

/-- The conductor exponent of the Godement–Jacquet standard factor on
the division algebra, as in Henniart §4.2, p. 53. -/
axiom exponent (x : B.Classes) : ℕ

def ScalarAt (x : B.Classes) (π : Fˣ) (b : ℂˣ) : Prop :=
  ∀ X : B.Cuspidal, B.cls X = x → ∀ v : X.rep,
    X.rep.ρ (Units.map (algebraMap F B.D).toMonoidHom π) v = (b : ℂ) • v

def Fiber (π : Fˣ) (n : ℕ) (b : ℂˣ) :=
  {x : B.Classes // B.exponent x = n ∧ B.ScalarAt x π b}

end Division

def AutoClass.ScalarAt (a : AutoClass F) (π : Fˣ) (b : ℂˣ) : Prop :=
  ∀ A : Auto F, A.cls = a → ∀ v : A.space,
    A.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom π) v = (b : ℂ) • v

/-- The conductor, as opposed to the Swan conductor, indexes the
numerical theorem. -/
def WeilFiber (π : Fˣ) (n : ℕ) (b : ℂˣ) :=
  {r : WeilClass F // artinConductor F r.out.rep = n ∧ r.det π = b}

namespace Division

/-- Koch 1980, as restated for rank three in Henniart §4.5, p. 56.
Geometric reciprocity is used in Henniart §2.6, p. 16. The statement is
restricted here to mixed characteristic and residue characteristic three. -/
axiom koch [CharZero F] [CharP (ResidueField F) 3] (B : Division F)
    (π : Fˣ) (hπ : ord F (π:F) = 1) (n : ℕ) (b : ℂˣ) :
    Finite (B.Fiber π n b) ∧ Finite (WeilFiber π n b) ∧
    Nat.card (B.Fiber π n b) = Nat.card (WeilFiber π n b)

/-- Henniart, Theorem 4.2(b,c), pp. 53–54, and Proposition 5.1(a),
p. 77. This compares Dˣ and GL₃ only, preserving central characters
and conductor exponents. -/
axiom jacquet_langlands (B : Division F) :
    ∃ e : B.Classes ≃ AutoClass F,
      (∀ x, (e x).swan + 3 = B.exponent x) ∧
      ∀ x π b, B.ScalarAt x π b ↔ (e x).ScalarAt π b

end Division

end GL3LLC.RankThree
