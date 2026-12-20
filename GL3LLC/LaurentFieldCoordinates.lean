import GL3LLC.LaurentCoordinates
import GL3LLC.LaurentConstants
import GL3LLC.LaurentEmbeddingUnique
import GL3LLC.CubicResidueData
import GL3LLC.WittCritical

/-!
# Laurent coordinates adapted to a totally ramified cubic extension

The fixed uniformizer of the base gives the Laurent series T in source
coordinates. A principal-unit adjustment of the source uniformizer makes
the product of T and the critical parameter a single Laurent monomial.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LaurentEmbedding CloseFields CubicResidueData WittPolar

noncomputable section

private def constantsEquiv {k K : Type} [Field k] [Field K] (e : k ≃+* K) :
    k⸨X⸩ ≃+* K⸨X⸩ :=
  RingEquiv.ofRingHom (WittLift.map e.toRingHom) (WittLift.map e.symm.toRingHom)
    (by
      ext x i
      rw [RingHom.comp_apply, WittLift.map_coeff, WittLift.map_coeff, RingHom.id_apply]
      exact e.apply_symm_apply _)
    (by
      ext x i
      rw [RingHom.comp_apply, WittLift.map_coeff, WittLift.map_coeff, RingHom.id_apply]
      exact e.symm_apply_apply _)

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [CharP F 3]

local notation "k" => ResidueField F

/-- In equal characteristic the coefficient field section is natural under
valuative extensions. The difference between the two lifts has positive
order and is fixed by a nonidentity power of Frobenius. -/
theorem teichmuller_extension (c : k) :
    algebraMap F E (teichmuller F c : F) =
      (teichmuller E (extensionResidueMap F E c) : E) := by
  letI : CharP E 3 := CharP.of_ringHom_of_ne_zero (algebraMap F E) 3 (by decide)
  letI : CharP k 3 := CharP.of_ringHom_of_ne_zero (residueMap F) 3 (by decide)
  letI := residueFieldFintype F
  obtain ⟨n, -, hq⟩ := FiniteField.card k 3
  let a := algebraMap (ringOfIntegers F) (ringOfIntegers E) (teichmuller F c)
  let b := teichmuller E (extensionResidueMap F E c)
  have he : (a - b) ^ Fintype.card k = a - b := by
    unfold a b
    rw [hq, sub_pow_char_pow, ← hq, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
      FiniteField.pow_card]
  have hm : (a : E) - b ∈ lattice E 1 := by
    apply (residueMap_eq_residueMap_iff E a b).mp
    unfold a b
    rw [residueMap_teichmuller]
    exact (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
      (ValuativeRel.valuation F) (ValuativeRel.valuation E) (teichmuller F c)).symm.trans
        (congrArg (extensionResidueMap F E) (residueMap_teichmuller F c))
  change (a : E) = b
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff E).mpr hn)
  change (d : WithTop ℤ) = ord E ((a : E) - b) at hd
  have hpos : 0 < d := by
    rw [mem_lattice, ← hd, WithTop.coe_le_coe] at hm
    omega
  have he' : ((a : E) - b) ^ Fintype.card k = (a : E) - b :=
    congrArg (fun z : ringOfIntegers E => (z : E)) he
  have ho := congrArg (ord E) he'
  rw [ord_pow, ← hd, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at ho
  exact (ne_of_gt (lt_mul_of_one_lt_left hpos
    (show (1 : ℤ) < Fintype.card k by exact_mod_cast Fintype.one_lt_card))) ho

variable [Module.Finite F E]

/-- Choose the source uniformizer compatibly with the fixed base
uniformizer and the signed monomial attached to β. -/
theorem laurent_field_coordinates
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (t : Fˣ) (ht : ord F (t : F) = 1)
    (m : ℕ) (hp : ¬3 ∣ m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ)) :
    ∃ (e : k⸨X⸩ ≃+* E) (T : k⸨X⸩) (hT : 0 < T.order) (c : kˣ),
      T.order = 3 ∧ T * e.symm β = criticalB m c ∧
      (∀ x, e (embed T hT x) = algebraMap F E (laurentCoordinates F (t : F) ht x)) ∧
      (∀ x, ord E (e x) = ord k⸨X⸩ x) ∧ Continuous e ∧ Continuous e.symm := by
  letI : CharP E 3 := CharP.of_ringHom_of_ne_zero (algebraMap F E) 3 (by decide)
  obtain ⟨u, a, hu, he⟩ := exists_uniformizer F E hdeg hres t ht m hp β hβ
  let f := commonResidue F E hdeg hres
  let c := Units.map f.symm.toRingHom.toMonoidHom a
  let e := (constantsEquiv f).trans (laurentCoordinates E (u : E) hu)
  have ho (x : k⸨X⸩) : ord E (e x) = ord k⸨X⸩ x := by
    rw [show e x = laurentCoordinates E (u : E) hu (WittLift.map f.toRingHom x) from rfl,
      laurentCoordinates_ord]
    exact LaurentConstants.Extension.ord_algebraMap_apply f.toRingHom x
  let T := e.symm (algebraMap F E (t : F))
  have ht' : e T = algebraMap F E (t : F) := e.apply_symm_apply _
  have hn : T ≠ 0 := by
    rw [← map_ne_zero_iff e e.injective, ht', map_ne_zero_iff _ (algebraMap F E).injective]
    exact t.ne_zero
  have hr := ramification_three F E hdeg hres
  have h3 : T.order = 3 := by
    apply WithTop.coe_eq_coe.mp
    rw [← ord_laurent hn, ← ho, ht', ord_algebraMap, hr, ht]
    norm_cast
  have hT : 0 < T.order := h3.symm ▸ (by decide : (0 : ℤ) < 3)
  refine ⟨e, T, hT, c, h3, ?_, ?_, ho, ?_, ?_⟩
  · apply e.injective
    rw [map_mul, ht', RingEquiv.apply_symm_apply, he]
    change _ = laurentCoordinates E (u : E) hu (WittLift.map f.toRingHom (criticalB m c))
    rw [criticalB, LaurentConstants.map_single, laurentCoordinates_single,
      show f.toRingHom (c : k) = (a : ResidueField E) from f.apply_symm_apply _]
  · let g := e.symm.toRingHom.comp
      ((algebraMap F E).comp (laurentCoordinates F (t : F) ht).toRingHom)
    have hg (x : k⸨X⸩) :
        e (g x) = algebraMap F E (laurentCoordinates F (t : F) ht x) :=
      e.apply_symm_apply _
    have hc (z : k) : g (HahnSeries.C z) = HahnSeries.C z := by
      apply e.injective
      rw [hg, laurentCoordinates_C, teichmuller_extension]
      change _ = laurentCoordinates E (u : E) hu (WittLift.map f.toRingHom (HahnSeries.C z))
      rw [HahnSeries.C_apply, LaurentConstants.map_single, ← HahnSeries.C_apply,
        laurentCoordinates_C]
      rfl
    have hx : g (HahnSeries.single 1 1) = T := by
      apply e.injective
      rw [hg, laurentCoordinates_X, ht']
    have hgo (x : k⸨X⸩) : (g x).order = T.order * x.order := by
      by_cases hz : x = 0
      · simp [hz]
      apply WithTop.coe_eq_coe.mp
      rw [← ord_laurent ((map_ne_zero_iff _ g.injective).mpr hz), ← ho, hg, ord_algebraMap,
        hr, laurentCoordinates_ord, ord_laurent hz, ← WithTop.coe_nsmul,
        nsmul_eq_mul, h3]
      norm_cast
    intro x
    rw [← eq_embed T hT g hc hx hgo, hg]
  · exact (continuous_laurentCoordinates E (u : E) hu).comp
      (LanglandsFirstMainLemma.continuous_algebraMap k⸨X⸩ (LaurentConstants.Extension f.toRingHom))
  · exact (LanglandsFirstMainLemma.continuous_algebraMap (ResidueField E)⸨X⸩
      (LaurentConstants.Extension f.symm.toRingHom)).comp
        (continuous_laurentCoordinates_symm E (u : E) hu)

end

end GL3LLC.Fourier
