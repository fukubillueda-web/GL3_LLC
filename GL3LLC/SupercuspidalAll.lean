import GL3LLC.CloseCounts
import GL3LLC.CloseAdditive
import GL3LLC.CloseMultiplicative

/-!
# Supercuspidal correspondence in every characteristic

For each finite bound on twisting conductors, choose a sufficiently close
characteristic-zero field. Transfer just the bounded identities back, then
use finiteness of one normalized family over the original field. No choice
of a compatible tower of approximations is required.

This is an auxiliary argument. The finite-precision comparison in the
appendix and the construction by local Fourier transform have separate
proof obligations.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

namespace RankThree

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem AutoClass.scalar_iff_scalarAt (a : AutoClass F) (ω : ContinuousQuasiChar F) :
    a.Scalar ω ↔ ∀ x, a.ScalarAt x (ω x) := by
  constructor
  · rintro h x A rfl
    exact ((A.scalar_cls _).mp h) x
  · intro h
    obtain ⟨A,rfl⟩ := Auto.cls_surjective a
    exact (A.scalar_cls _).mpr fun x => h x A rfl

end RankThree

namespace CloseFields.Proximity

open RankThree

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {M : ℕ}

/-- A matching over K supplies every identity within the precision
window over F. The automorphic and Weil transports are independent. -/
theorem pullback (C : Proximity F K (precision M)) (hM : 1 ≤ M)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (e : AutoClass K ≃ WeilClass K) (he : Correspondence K e)
    (a : AutoClass F) (ha : a.swan ≤ 3 * M) :
    ∃ r : WeilClass F, BoundedMatch ψ M a r := by
  have hn : 0 < precision M := by unfold precision; omega
  have hp : M < precision M := by unfold precision; omega
  obtain ⟨φ,hφ,hadd⟩ := C.exists_compatibleAdd hn ψ hψ
  obtain ⟨f,hf,ho,hA⟩ := kazhdan C hM
  obtain ⟨g,_,hd,hW⟩ := deligne C hn
  let A : {b : AutoClass F // b.swan ≤ 3 * M} := ⟨a,ha⟩
  have h := (he.1 φ (f A).val _).mpr rfl
  have hsw := ((standardMatch_iff φ hφ _ _).mp h).swan hφ
  have hbound : (e (f A).val).swan < 3 * precision M := by
    rw [hsw,hf]
    exact lt_of_le_of_lt A.property (by omega)
  obtain ⟨R,hR⟩ := g.surjective ⟨_,hbound⟩
  have hr : (g R).val = e (f A).val := congrArg Subtype.val hR
  refine ⟨R.val, (AutoClass.scalar_iff_scalarAt _ _).mpr ?_, ?_⟩
  · intro x
    obtain ⟨y,hxy⟩ := C.exists_rel hn x
    apply (ho A x y _ hxy).mpr
    rw [hd R x y hxy,hr]
    exact (AutoClass.scalar_iff_scalarAt _ _).mp h.1 y
  · intro ν hν s
    obtain ⟨η,heq,hνη⟩ := C.exists_compatible hn ν (hν.trans hp.le)
    have hη := heq.le.trans hν
    rw [hW ψ φ hψ hφ hadd R ν η (hν.trans hp.le) (hη.trans hp.le) hνη s,hr,
      h.2 η s,← hA ψ φ hψ hφ hadd A ν η hν hη hνη s]
    exact (a.twist ν).epsilon_normalized ψ hψ s

end CloseFields.Proximity

namespace RankThree

open CloseFields

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem equal_bounded [CharP F 3] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π:F) = 1) (a : AutoClass F) (d : ℕ) :
    ∃ r : WeilClass F, BoundedMatch ψ d a r := by
  let M := a.swan + d + 1
  obtain ⟨K,_,_,_,_,_,_,C,_⟩ := exists_pointed_approximation π hπ (precision M)
    (by unfold precision; omega)
  obtain ⟨e,he,_⟩ := mixed_supercuspidal K
  obtain ⟨r,hr⟩ := C.pullback (by omega) ψ hψ e he a (by omega)
  exact ⟨r,hr.mono (by omega)⟩

theorem equal_positive [CharP F 3] (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π:F) = 1) (a : AutoClass F) (ha : 0 < a.swan) :
    ∃ r : WeilClass F, Match ψ a r :=
  match_of_bounded_twists ψ hψ π hπ a (finite_counts π hπ a.swan ha).2.1
    (equal_bounded ψ hψ π hπ a)

variable (F)

theorem equal_supercuspidal [CharP F 3] :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  haveI : CharP (ResidueField F) 3 :=
    residue_three (RingEquiv.refl (Trunc F 1)) (by decide)
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π : Fˣ := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  have pos {m : ℕ} (h : ¬ 3 ∣ m) : 0 < m :=
    Nat.pos_of_ne_zero (fun e => h (e ▸ dvd_zero 3))
  obtain ⟨e,⟨he,_⟩,_⟩ := correspondence_of_counts ψ hψ π hx
    (fun a h => equal_positive ψ hψ π hx a (pos h))
    (fun m h => let t := finite_counts π hx m (pos h); ⟨t.1,t.2.1⟩)
  exact correspondence_of_graph ψ hψ e he

/-- The graph of the all-twists matching relation, for all local fields
and all nontrivial continuous additive characters. -/
theorem supercuspidal :
    ∃! e : AutoClass F ≃ WeilClass F, Correspondence F e := by
  by_cases h : ringChar F = 3
  · haveI : CharP F 3 := h ▸ (inferInstance : CharP F (ringChar F))
    exact equal_supercuspidal F
  exact supercuspidal_of_ne_three F h

end RankThree
end GL3LLC
