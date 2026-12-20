import GL3LLC.AutomorphicCharacterModel

/-!
# Right cosets of the sum-zero plane subgroup

The sum of the three diagonal residues defines a homomorphism from the
positive layer onto the additive residue field. Its kernel is the plane
subgroup, and the digits (z, 0, 0) give a section on the underlying sets.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits IwahoriPlane IwahoriDigits IwahoriCosets

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (h : ℕ) (hh : 0 < h)

private theorem digit_exists (g : U F (h : ℤ) (by omega)) :
    ∃! x, (rep F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
        (pow_mem F E hdeg hres pi hpi h) x)⁻¹ * g.val ∈
        U F ((h : ℤ) + 1) (by omega) := by
  have hp : ord E ((pi : E) ^ h) = ((h : ℤ) : WithTop ℤ) := by
    rw [ord_pow, ord_uniformizer E hpi]
    simp
  simp only [rep_inv_mul_mem_iff]
  exact exists_unique_emb_digit F E hdeg hres pi hpi _ hp (g.val.val - 1) g.property

private def digit (g : U F (h : ℤ) (by omega)) : Fin 3 → ResidueField F :=
  (digit_exists F E hdeg hres pi hpi h hh g).exists.choose

/-- The quotient coordinate is the sum of the three graded entries. -/
def planeCoordinate :
    U F (h : ℤ) (by omega) →* Multiplicative (ResidueField F) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (∑ i, digit F E hdeg hres pi hpi h hh g i))
    (by
      intro g k
      have hg := (digit_exists F E hdeg hres pi hpi h hh g).exists.choose_spec
      have hk := (digit_exists F E hdeg hres pi hpi h hh k).exists.choose_spec
      have hd : digit F E hdeg hres pi hpi h hh (g * k) =
          digit F E hdeg hres pi hpi h hh g + digit F E hdeg hres pi hpi h hh k :=
        (digit_exists F E hdeg hres pi hpi h hh (g * k)).unique
          (digit_exists F E hdeg hres pi hpi h hh (g * k)).exists.choose_spec
          (mul_digit F _ _ _ _ hg hk)
      simp only [hd, Pi.add_apply, Finset.sum_add_distrib, ofAdd_add])

theorem mem_planeGroup_iff (g : U F (h : ℤ) (by omega)) :
    g.val ∈ planeGroup F E hdeg hres pi hpi h hh ↔
      planeCoordinate F E hdeg hres pi hpi h hh g = 1 := by
  change _ ↔ ∑ i, digit F E hdeg hres pi hpi h hh g i = 0
  have he := digit_exists F E hdeg hres pi hpi h hh g
  constructor
  · rintro ⟨x, hx⟩
    have hdx : digit F E hdeg hres pi hpi h hh g = x.val := he.unique he.exists.choose_spec hx
    rw [hdx]
    exact x.property
  · intro hd
    exact ⟨⟨_, hd⟩, he.exists.choose_spec⟩

/-- A right coset representative for each residue. -/
def planeTransversal (z : ResidueField F) : Group3 F :=
  rep F (h : ℤ) (by omega) (emb F E hdeg hres pi hpi ((pi : E) ^ h))
    (pow_mem F E hdeg hres pi hpi h) ![z, 0, 0]

theorem planeTransversal_mem (z : ResidueField F) :
    planeTransversal F E hdeg hres pi hpi h hh z ∈ U F (h : ℤ) (by omega) :=
  rep_mem F _ _ _ _ _

theorem planeCoordinate_transversal (z : ResidueField F) :
    planeCoordinate F E hdeg hres pi hpi h hh
      ⟨_, planeTransversal_mem F E hdeg hres pi hpi h hh z⟩ = Multiplicative.ofAdd z := by
  let g : U F (h : ℤ) (by omega) := ⟨_, planeTransversal_mem F E hdeg hres pi hpi h hh z⟩
  have he := digit_exists F E hdeg hres pi hpi h hh g
  have hdz : digit F E hdeg hres pi hpi h hh g = ![z, 0, 0] :=
    he.unique he.exists.choose_spec (by simp [g, planeTransversal])
  change ∑ i, digit F E hdeg hres pi hpi h hh g i = z
  rw [hdz, Fin.sum_univ_three]
  exact (add_zero _).trans (add_zero _)

theorem planeTransversal_eq (z w : ResidueField F)
    (hzw : planeTransversal F E hdeg hres pi hpi h hh z *
      (planeTransversal F E hdeg hres pi hpi h hh w)⁻¹ ∈ planeGroup F E hdeg hres pi hpi h hh) :
    z = w := by
  let t (u : ResidueField F) : U F (h : ℤ) (by omega) :=
    ⟨_, planeTransversal_mem F E hdeg hres pi hpi h hh u⟩
  have he := (mem_planeGroup_iff F E hdeg hres pi hpi h hh (t z * (t w)⁻¹)).mp hzw
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  simpa only [t, planeCoordinate_transversal, EmbeddingLike.apply_eq_iff_eq] using he

theorem mem_transversal_coset (g : U F (h : ℤ) (by omega)) (z : ResidueField F)
    (hz : planeCoordinate F E hdeg hres pi hpi h hh g = Multiplicative.ofAdd z) :
    g.val * (planeTransversal F E hdeg hres pi hpi h hh z)⁻¹ ∈
      planeGroup F E hdeg hres pi hpi h hh := by
  let t : U F (h : ℤ) (by omega) := ⟨_, planeTransversal_mem F E hdeg hres pi hpi h hh z⟩
  apply (mem_planeGroup_iff F E hdeg hres pi hpi h hh (g * t⁻¹)).mpr
  rw [map_mul, map_inv, mul_inv_eq_one, hz]
  exact (planeCoordinate_transversal F E hdeg hres pi hpi h hh z).symm

theorem exists_planeTransversal (g : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega)) :
    ∃ z, g * (planeTransversal F E hdeg hres pi hpi h hh z)⁻¹ ∈
      planeGroup F E hdeg hres pi hpi h hh := by
  let u := planeCoordinate F E hdeg hres pi hpi h hh ⟨g, hg⟩
  exact ⟨u.toAdd, mem_transversal_coset F E hdeg hres pi hpi h hh ⟨g, hg⟩ u.toAdd
    (Multiplicative.ofAdd.apply_symm_apply u).symm⟩

theorem U_conj_planeGroup (g : Group3 F) (hg : g ∈ U F (h : ℤ) (by omega))
    (k : Group3 F) (hk : k ∈ planeGroup F E hdeg hres pi hpi h hh) :
    g * k * g⁻¹ ∈ planeGroup F E hdeg hres pi hpi h hh := by
  let G : U F (h : ℤ) (by omega) := ⟨g, hg⟩
  let L : U F (h : ℤ) (by omega) := ⟨k, K_le_U F _ _ _ _ hk⟩
  have he := (mem_planeGroup_iff F E hdeg hres pi hpi h hh L).mp hk
  apply (mem_planeGroup_iff F E hdeg hres pi hpi h hh (G * L * G⁻¹)).mpr
  rw [map_mul, map_mul, he, mul_one, map_inv, mul_inv_cancel]

end

end GL3LLC.AutomorphicCubic
