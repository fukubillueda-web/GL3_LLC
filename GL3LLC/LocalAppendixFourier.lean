import GL3LLC.LocalAppendixGraph

/-!
# The explicit Fourier witness on the common graph (16.2 and A.3)
-/
open LanglandsFirstMainLemma
namespace GL3LLC.CloseFields
open LocalWeil RankThree WeilTransport
noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every uniformizer gives a presentation of this particular parameter. -/
def HasFourierModel [CharP F 3] (b : AutoClass F) (s : WeilClass F) : Prop :=
  ∀ (t : Fˣ) (ht : ord F (t : F) = 1),
    ∃ (A : Auto F) (hp : ¬ 3 ∣ A.cls.swan) (C : CubicParameter F A.cls.swan)
      (ξ : ContinuousQuasiChar C.E) (R : Weil F),
      A.cls = b ∧ C.Minimal ∧ C.IsAdapted (Fourier.coordinatePsi F t ht) ∧
      C.Model (Fourier.coordinatePsi F t ht) A.rep ξ ∧
      DirectCheck.Checked.Fourier.Realizes F t ht C.E A.cls.swan hp C.β ξ R ∧
      R.cls = s ∧ R.det = Fourier.pullLine F C.E ξ ∧ R.cls.swan = A.cls.swan ∧
      ∀ ψ : LocalAddCharData F, StandardMatch ψ A.cls R.cls

theorem fourier_of_match [CharP F 3] {b : AutoClass F} {s : WeilClass F}
    {φ : LocalAddCharData F} (hφ : φ.conductor = -1) (hp : ¬ 3 ∣ b.swan)
    (hm : Match φ b s) : HasFourierModel b s := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective b
  intro t ht
  obtain ⟨C,ξ,R,hmin,had,hmod,hR,hd,hs,h⟩ :=
    DirectCheck.Checked.ManuscriptProof.Fourier.prime_swan t ht A hp
  refine ⟨A,hp,C,ξ,R,rfl,hmin,had,hmod,hR,?_,hd,hs,h⟩
  obtain ⟨e,he,_⟩ := DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier F
  exact ((he.1 φ A.cls R.cls).mp (h φ)).symm.trans
    ((he.1 φ A.cls s).mp ((standardMatch_iff φ hφ _ _).mpr hm))

section Mixed

variable [CharZero F] [CharP (ResidueField F) 3] (e : ℤ) (he : 0 < e)
    (h3 : ord F (3 : F) = (e : WithTop ℤ))
    (π : ringOfIntegers F) (hπ : (ValuativeRel.valuation F).IsUniformizer (π : F))
    (a : AutoClass F) (h : 2*(a.swan:ℤ) < 3*e)

/-- Proposition A.3 at its sharp level. The transferred type, the
equal-characteristic Fourier parameter and the inverse Weil parameter
are exhibited on the same pointed triple and the same all-rank graph. -/
theorem local_small_conductor_comparison_with_fourier (hp : ¬ 3 ∣ a.swan)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) :
    let n := sharpLevel a.swan
    let C := sharpProximity e he h3 π hπ a h
    ∃ (R : Subgroup (W F × W (LaurentSeries (ResidueField F))))
      (g : WeilWindow F n ≃ WeilWindow (LaurentSeries (ResidueField F)) n)
      (b : AutoClass (LaurentSeries (ResidueField F)))
      (φ : LocalAddCharData (LaurentSeries (ResidueField F))) (r : WeilWindow F n),
      DeligneGraph C R ∧ C.Transport g ∧
      (∀ x y, g x = y ↔ WeilTransport.Paired R x.val.out.rep y.val.out.rep) ∧
      b.swan = a.swan ∧ C.AutoFactors a b ∧ C.TypeTransfer a.swan a b ∧
      φ.conductor = -1 ∧ C.CompatibleAdd ψ φ ∧ Match φ b (g r).val ∧
      HasFourierModel b (g r).val ∧
      WeilTransport.Paired R r.val.out.rep (g r).val.out.rep ∧ Match ψ a r.val := by
  obtain ⟨R,g,b,φ,r,hR,hg,heq,hb,hf,ht,hφ,hadd,hs,hp',hm⟩ :=
    local_small_conductor_comparison_on_graph e he h3 π hπ a h hp ψ hψ
  exact ⟨R,g,b,φ,r,hR,hg,heq,hb,hf,ht,hφ,hadd,hs,
    fourier_of_match hφ (hb.symm ▸ hp) hs,hp',hm⟩

end Mixed
end
end GL3LLC.CloseFields
