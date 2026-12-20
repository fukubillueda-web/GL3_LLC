import GL3LLC.LanglandsQuotients
import GL3LLC.SegmentFactors

/-!
# The classical automorphic classification and standard factors

The representation spaces, the Steinberg quotients of flag functions,
the normalized parabolic actions, and the maps from induced representations
are defined in the preceding modules. None of the classification and
factor inputs takes a Galois parameter.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Bernstein–Zelevinsky, as recalled by Zelevinsky (1980), p. 171. -/
axiom IrrClass.admissible (a : IrrClass F) : a.Admissible

/-- The standard Godement–Jacquet factors on irreducible admissible classes. -/
axiom IrrClass.standardL (a : IrrClass F) (s : ℂ) : ℂ

axiom IrrClass.standardEpsilon (a : IrrClass F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ

/-- The Langlands classification and the segment description of discrete
series, specialized to total rank three. The quotient criterion includes
independence of the order of equal exponents. -/
axiom classification (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ J : AData F ≃ IrrClass F, ∀ (π : Fˣ), ord F (π : F) = 1 →
      ∀ (d : AData F) (l : List (ABlock F)), (l : Multiset (ABlock F)) = d.val →
        Ordered π l → ∀ a, QuotientOf l a ↔ J d = a

/-- Jacquet (1979), §3 including Theorem 3.4. The standard factors on
the right are the supercuspidal factors or the character-segment formulas
for lengths 1, 2 and 3. See CitedInputSources for the explicit rank-two
and rank-three formulas in the normalized conventions. -/
axiom jacquet (π : Fˣ) (hπ : ord F (π : F) = 1) (l : List (ABlock F))
    (ho : Ordered π l) (a : IrrClass F) (ha : a.Admissible) (hq : QuotientOf l a)
    (ψ : LocalAddCharData F) (s : ℂ) :
    a.standardL s = ((l : Multiset (ABlock F)).map (ABlock.standardL π s)).prod ∧
    a.standardEpsilon ψ s =
      ((l : Multiset (ABlock F)).map (ABlock.standardEpsilon π ψ s)).prod

variable (F)

def J : AData F ≃ IrrClass F := (classification F).choose

theorem exists_uniformizer : ∃ π : Fˣ, ord F (π:F) = 1 := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  exact ⟨Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx])),hx⟩

variable {F}

theorem quotient_iff (π : Fˣ) (hπ : ord F (π : F) = 1)
    (d : AData F) (l : List (ABlock F)) (hl : (l : Multiset (ABlock F)) = d.val)
    (ho : Ordered π l) (a : IrrClass F) : QuotientOf l a ↔ J F d = a :=
  (classification F).choose_spec π hπ d l hl ho a

theorem quotient_spec (π : Fˣ) (hπ : ord F (π : F) = 1) (d : AData F) :
    ∃ l : List (ABlock F), (l : Multiset (ABlock F)) = d.val ∧ Ordered π l ∧
      QuotientOf l (J F d) := by
  obtain ⟨l,hl,ho⟩ := exists_ordered π d.val
  exact ⟨l,hl,ho,(quotient_iff π hπ d l hl ho _).mpr rfl⟩

theorem quotient_unique (π : Fˣ) (hπ : ord F (π : F) = 1) (l : List (ABlock F))
    (hd : Block.total (l : Multiset (ABlock F)) = 3) (ho : Ordered π l) :
    ∃! a, QuotientOf l a := by
  let d : AData F := ⟨_,hd⟩
  exact ⟨J F d, (quotient_iff π hπ d l rfl ho _).mpr rfl,
    fun a h => ((quotient_iff π hπ d l rfl ho a).mp h).symm⟩

theorem J_single (a : RankThree.AutoClass F) :
    J F (Blocks.single a) = ofSuper a := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  exact (quotient_iff π hπ (Blocks.single a) [.three a] rfl
    (by simp [Ordered]) _).mp (.super a)

theorem J_scalar (d : AData F) : (J F d).Scalar (d.val.map ABlock.omega).prod := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  obtain ⟨l,hl,_,hq⟩ := quotient_spec π hπ d
  rw [← hl]
  exact hq.scalar

theorem J_twist (d : AData F) (ν : ContinuousQuasiChar F) :
    J F (d.twist ν) = (J F d).twist ν := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  obtain ⟨l,hl,ho,hq⟩ := quotient_spec π hπ d
  have ht := ho.twist ABlock.exists_scalar ν
  refine (quotient_iff π hπ _ _ ?_ ht _).mp (hq.twist ν)
  exact congrArg (Multiset.map (fun b : ABlock F => b.twist ν)) hl

theorem J_factors (d : AData F) (π : Fˣ) (hπ : ord F (π : F) = 1)
    (ψ : LocalAddCharData F) (s : ℂ) :
    (J F d).standardL s = (d.val.map (ABlock.standardL π s)).prod ∧
    (J F d).standardEpsilon ψ s = (d.val.map (ABlock.standardEpsilon π ψ s)).prod := by
  obtain ⟨l,hl,ho,hq⟩ := quotient_spec π hπ d
  rw [← hl]
  exact jacquet π hπ l ho _ (J F d).admissible hq ψ s

end
end GL3LLC.Full
