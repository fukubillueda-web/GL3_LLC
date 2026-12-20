import GL3LLC.UnramifiedCubicOrbit
import GL3LLC.RankThreeClasses

/-!
# Galois orbits and unramified cubic Weil classes

Induction identifies the orbits of regular characters of a fixed unramified
cubic with the rank-three Weil classes having three unramified self-twists.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil BoundaryCharacterAction

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]

/-- Characters of the extension whose Galois stabilizer is trivial. -/
abbrev Reg := {ξ : ContinuousQuasiChar L // Regular F L ξ}

/-- The orbit relation of Galois pullback on regular characters. -/
def orbitSetoid : Setoid (Reg F L) where
  r ξ η := ∃ g : L ≃ₐ[F] L, pull g ξ.val = η.val
  iseqv := by
    refine ⟨fun ξ => ⟨1, by rw [pull_one]; rfl⟩, ?_, ?_⟩
    · rintro ξ η ⟨g,h⟩
      exact ⟨g.symm, by rw [← h, ← pull_symm, MulEquiv.symm_apply_apply]⟩
    · rintro ξ η ζ ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨g * h, by rw [pull_mul, hg, hh]⟩

/-- Galois orbits of regular characters. -/
def Orbit := Quotient (orbitSetoid F L)

def orbit (ξ : Reg F L) : Orbit F L := Quotient.mk (orbitSetoid F L) ξ

theorem orbit_eq_iff (ξ η : Reg F L) :
    orbit F L ξ = orbit F L η ↔ ∃ g : L ≃ₐ[F] L, pull g ξ.val = η.val :=
  Quotient.eq

theorem orbit_surjective : Function.Surjective (orbit F L) :=
  Quotient.mk_surjective

variable [IsGalois F L] (hdeg : Module.finrank F L = 3)

/-- Induction of a regular character, bundled with the rank-three conditions. -/
noncomputable def induction (ξ : Reg F L) : Weil F where
  rep := induced F L ξ.val
  dim := (induced_finrank F L ξ.val).trans hdeg
  sm := smooth_induced F L ξ.val
  irr := (irreducible_induced_iff F L hdeg ξ.val).mpr ξ.property

@[simp] theorem induction_rep (ξ : Reg F L) :
    (induction F L hdeg ξ).rep = induced F L ξ.val := rfl

theorem induction_cls_eq_iff (ξ η : Reg F L) :
    (induction F L hdeg ξ).cls = (induction F L hdeg η).cls ↔ orbit F L ξ = orbit F L η := by
  rw [Weil.cls_eq_iff, orbit_eq_iff]
  exact (induced_iso_iff F L hdeg ξ.val η.val).trans (exists_congr fun _ => eq_comm)

variable (hres : residueDegree F L = 3)

/-- Induction descends to a bijection onto the classes with three unramified self-twists. -/
noncomputable def weilEquiv : Orbit F L ≃ {V : WeilClass F // V.number = 3} := by
  let f : Orbit F L → {V : WeilClass F // V.number = 3} :=
    Quotient.lift (s := orbitSetoid F L)
      (fun ξ => ⟨(induction F L hdeg ξ).cls, unramifiedTwists_induced F L hdeg hres ξ.val⟩)
      (fun ξ η h => Subtype.ext ((induction_cls_eq_iff F L hdeg ξ η).mpr (Quotient.sound h)))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨ξ,rfl⟩ := orbit_surjective F L a
    obtain ⟨η,rfl⟩ := orbit_surjective F L b
    exact (induction_cls_eq_iff F L hdeg ξ η).mp (congrArg Subtype.val h)
  · rintro ⟨V,hV⟩
    obtain ⟨A,rfl⟩ := Weil.cls_surjective V
    obtain ⟨ξ,hξ,⟨i⟩⟩ := (unramified_orbit F L hdeg hres A.rep A.sm A.irr A.dim).mp hV
    refine ⟨orbit F L ⟨ξ,hξ⟩, Subtype.ext ?_⟩
    exact (Weil.cls_eq_iff (induction F L hdeg ⟨ξ,hξ⟩) A).mpr ⟨i.symm⟩

@[simp] theorem weilEquiv_orbit (ξ : Reg F L) :
    (weilEquiv F L hdeg hres (orbit F L ξ)).val = (induction F L hdeg ξ).cls := rfl

end GL3LLC.RankThree
