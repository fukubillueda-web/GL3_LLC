import GL3LLC.LocalSupercuspidal
import GL3LLC.LocalCloseLine

/-!
# The close-fields application from the local Fourier theorem

Choose the Laurent-series parameter by its graph. Transport back along
the given pointed isomorphism at the sharp level of the appendix.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

open RankThree
noncomputable section

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ}

namespace Proximity

variable [CharP (ResidueField F) 3]

variable (C : Proximity F L n)

/-- The equivalence may be fixed before choosing the representation or
the additive character. -/
theorem local_transported_match [CharP L 3] (a : AutoClass F) (b : AutoClass L)
    (hp : ¬ 3 ∣ a.swan) (hbound : 2*a.swan < 3*n) (hb : b.swan = a.swan)
    (hf : C.AutoFactors a b) (e : WeilWindow F n ≃ WeilWindow L n) (he : C.Transport e)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    ∃ (φ : LocalAddCharData L) (r : WeilWindow F n),
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (e r).val ∧ Match ψ a r.val := by
  obtain ⟨φ,hφ,hadd⟩ := C.exists_compatibleAdd (by omega) ψ hψ
  obtain ⟨e₀,he₀,_⟩ :=
    GL3LLC.DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier L
  let s := e₀ b
  have hs : Match φ b s := (standardMatch_iff φ hφ _ _).mp ((he₀.1 φ b s).mpr rfl)
  obtain ⟨hr,h⟩ := C.inverse_match a b hp hbound hb hf e he ψ φ hψ hφ hadd s hs
  refine ⟨φ,e.symm ⟨s,hr⟩,hφ,hadd,?_,h⟩
  rw [e.apply_symm_apply]
  exact hs

end Proximity

section Mixed

variable [CharZero F] [CharP (ResidueField F) 3] (e : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π : F))
    (a : AutoClass F) (h : 2*(a.swan:ℤ) < 3*e)

/-- Proposition (close-fields-comparison) with both transported classes.
The preceding inverse_match proves the assertion for any supplied
matching parameter on the Laurent series side. -/
theorem local_small_conductor_comparison (hp : ¬ 3 ∣ a.swan)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let n := sharpLevel a.swan
    let C := sharpProximity e he h3 π hπ a h
    ∃ (g : WeilWindow F n ≃ WeilWindow (LaurentSeries (ResidueField F)) n)
      (b : AutoClass (LaurentSeries (ResidueField F)))
      (φ : LocalAddCharData (LaurentSeries (ResidueField F))) (r : WeilWindow F n),
      C.Transport g ∧ b.swan = a.swan ∧ C.AutoFactors a b ∧ C.TypeTransfer a.swan a b ∧
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (g r).val ∧ Match ψ a r.val := by
  let C := sharpProximity e he h3 π hπ a h
  obtain ⟨hn,_,hlim⟩ := sharp_bounds _ e h
  haveI : CharP (ResidueField (LaurentSeries (ResidueField F))) 3 :=
    residue_three (RingEquiv.refl (Trunc (LaurentSeries (ResidueField F)) 1)) (by decide)
  obtain ⟨g,hg⟩ := C.exists_transport hn
  obtain ⟨b,hb,hf,ht⟩ := C.finite_type_transport a.swan (by omega) hp a rfl
  obtain ⟨φ,r,H⟩ := C.local_transported_match a b hp hlim hb hf g hg ψ hψ
  exact ⟨g,b,φ,r,hg,hb,hf,ht,H⟩

end Mixed
end
end GL3LLC.CloseFields

namespace GL3LLC.RankThree.Direct
open LocalPair

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Restrict the local graph to each Swan conductor, including zero. -/
theorem swan_slice_correspondence (m : ℕ) :
    ∃! g : {a : AutoClass F // a.swan = m} ≃ {r : WeilClass F // r.swan = m},
      ∀ ψ a r, StandardMatch ψ a.val r.val ↔ g a = r := by
  obtain ⟨e, he, _⟩ := GL3LLC.RankThree.Direct.supercuspidal F
  have hs (a : AutoClass F) : (e a).swan = a.swan := by
    simpa using he.twisted_swan a 1
  let g := Equiv.subtypeEquiv (p := fun a : AutoClass F => a.swan = m)
    (q := fun r : WeilClass F => r.swan = m) e (fun a => by rw [hs])
  refine ⟨g, ?_, ?_⟩
  · intro ψ a r
    rw [he.1, Subtype.ext_iff]
    rfl
  · intro f hf
    obtain ⟨ψ,_⟩ := CubicResidueData.exists_conductor_neg_one F
    exact Equiv.ext fun a => (hf ψ a (g a)).mp ((he.1 ψ a _).mpr rfl)


/-- Reading the explicit pair from any correspondence with the stated graph. -/
theorem pair_image {e : AutoClass F ≃ WeilClass F} (he : Correspondence F e)
    (P : Pair F) : e (BH.naive F (correct P).parameter).val = P.parameter.val := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  rw [← localEquiv_parameter]
  exact (he.1 ψ _ _).mp ((standardMatch_iff ψ hψ _ _).mpr (pair_match F ψ hψ P.parameter))

theorem unramified_image {e : AutoClass F ≃ WeilClass F} (he : Correspondence F e)
    (P : Pair F) (hu : ramificationIndex F P.E = 1) :
    e (BH.naive F P.parameter).val = P.parameter.val := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  have h := pair_image F he P
  rwa [← localEquiv_parameter,localEquiv_twist,(match_unramified P hu ψ hψ).2,AutoClass.twist_one] at h

end GL3LLC.RankThree.Direct
