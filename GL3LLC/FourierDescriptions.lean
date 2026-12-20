import GL3LLC.FourierCoordinates

/-!
# The explicit equal-characteristic branch of the correspondence

The existence and comparison of the Fourier construction are
proved before applying the graph characterization. The latter
then removes every choice of presentation, coordinates and twist.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open RankThree Fourier

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 3]
    (t : Fˣ) (ht : ord F (t : F) = 1)

namespace Fourier

/-- The comparison for an arbitrary positive prime-to-three
supercuspidal, with a witness to the Fourier construction. -/
theorem prime_swan (A : Auto F) (hp : ¬ 3 ∣ A.cls.swan) :
    ∃ (C : CubicParameter F A.cls.swan) (ξ : ContinuousQuasiChar C.E) (R : Weil F),
      C.Minimal ∧ C.IsAdapted (coordinatePsi F t ht) ∧ C.Model (coordinatePsi F t ht) A.rep ξ ∧
      Realizes F t ht C.E A.cls.swan hp C.β ξ R ∧
      R.det = pullLine F C.E ξ ∧ R.cls.swan = A.cls.swan ∧
      ∀ ψ : LocalAddCharData F, StandardMatch ψ A.cls R.cls := by
  letI : CharP (ResidueField F) 3 :=
    CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)
  have hψ := coordinatePsi_conductor F t ht
  obtain ⟨⟨C,hmin,had,_,ξ,hmodel,_⟩,_⟩ := CubicParameter.minimal_cubic_types F A.rep _
    hψ A.cls.swan A.superc (ringChar.eq _ 3) (A.swan_cls _ hψ).symm hp
  obtain ⟨I,χ,ha,hi⟩ := hmodel.2
  have hβ : ord C.E C.β = ↑(-(A.cls.swan : ℤ)) := by simpa using C.order
  obtain ⟨R,hR⟩ := realizes_exists F t ht C.E C.degree C.res C.pi C.uniformizer
    A.cls.swan hp C.β hβ ξ I χ ha A hi
  obtain ⟨hd,_,hs,_,h,_⟩ := coordinate_comparison F t ht C.E C.degree C.res C.pi C.uniformizer
    A.cls.swan hp C.β hβ ξ I χ ha A hi R hR
  exact ⟨C,ξ,R,hmin,had,hmodel,hR,hd,hs,h⟩

end Fourier

namespace RankThree.Correspondence

variable {e : AutoClass F ≃ WeilClass F} (he : Correspondence F e)

include he

/-- Every adapted presentation, with every allowable choice of
coordinates on the cubic field, computes the same twisted images. -/
theorem equal_image {m : ℕ} (hp : ¬ 3 ∣ m) (A : Auto F) (C : CubicParameter F m)
    (ξ : ContinuousQuasiChar C.E) (R : Weil F) (h : C.Model (coordinatePsi F t ht) A.rep ξ)
    (hR : Realizes F t ht C.E m hp C.β ξ R) :
    e A.cls = R.cls ∧ ∀ ν : ContinuousQuasiChar F, e (A.cls.twist ν) = R.cls.twist ν := by
  obtain ⟨I,χ,ha,hi⟩ := h.2
  obtain ⟨_,_,_,_,hm,_⟩ := coordinate_comparison F t ht C.E C.degree C.res C.pi C.uniformizer
    m hp C.β (by simpa using C.order) ξ I χ ha A hi R hR
  have heq := (he.1 _ _ _).mp (hm (coordinatePsi F t ht))
  exact ⟨heq,fun ν => (he.2 _ ν).trans (congrArg (fun r => WeilClass.twist r ν) heq)⟩

theorem equal_minimal (A : Auto F) (hp : ¬ 3 ∣ A.cls.swan) :
    ∃ (C : CubicParameter F A.cls.swan) (ξ : ContinuousQuasiChar C.E) (R : Weil F),
      C.Minimal ∧ C.IsAdapted (coordinatePsi F t ht) ∧ C.Model (coordinatePsi F t ht) A.rep ξ ∧
      Realizes F t ht C.E A.cls.swan hp C.β ξ R ∧ e A.cls = R.cls := by
  obtain ⟨C,ξ,R,hmin,had,hmodel,hR,_,_,hm⟩ := prime_swan t ht A hp
  exact ⟨C,ξ,R,hmin,had,hmodel,hR,(he.1 _ _ _).mp (hm (coordinatePsi F t ht))⟩

theorem equal_untwist (A : Auto F) (ha : A.cls.number ≠ 3) :
    ∃ (ν : ContinuousQuasiChar F) (hp : ¬ 3 ∣ (A.twist ν).cls.swan)
      (C : CubicParameter F (A.twist ν).cls.swan) (ξ : ContinuousQuasiChar C.E) (R : Weil F),
      0 < (A.twist ν).cls.swan ∧ C.Minimal ∧ C.IsAdapted (coordinatePsi F t ht) ∧
      C.Model (coordinatePsi F t ht) (A.twist ν).rep ξ ∧
      Realizes F t ht C.E (A.twist ν).cls.swan hp C.β ξ R ∧ e A.cls = R.cls.twist ν⁻¹ := by
  obtain ⟨ν,hpos,hp⟩ := A.cls.lower (coordinatePsi_conductor F t ht) ha
  rw [← Auto.cls_twist] at hpos hp
  obtain ⟨C,ξ,R,hmin,had,hmodel,hR,heq⟩ := he.equal_minimal t ht (A.twist ν) hp
  refine ⟨ν,hp,C,ξ,R,hpos,hmin,had,hmodel,hR,?_⟩
  rw [← heq,Auto.cls_twist,he.2,WeilClass.twist_cancel]

end RankThree.Correspondence

end
end GL3LLC
