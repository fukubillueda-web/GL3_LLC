import GL3LLC.IwahoriQuadraticCharacter
import GL3LLC.CubicWildDifferent

/-!
# Restriction of the plane character to the embedded field

Integral field multipliers act by the same residue on the three graded
lines. Their traces therefore vanish modulo the maximal ideal when the
residue characteristic is three, including for inseparable cubics. This
removes the quadratic correction both on the field intersection and on
the next Iwahori layer in `lem:even-adapted-character-model`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriPlaneField

open GodementJacquet AutomorphicCubic Section17IwahoriPowers CubicIwahoriBasis
open IwahoriUnits IwahoriPlane

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (h : ℕ) (hh : 0 < h) (β : E) (hβ : ord E β = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ))

private theorem unit_mem_iff (t : Eˣ) (j : ℕ) (hj : 0 < j) :
    t ∈ unitFiltration E j ↔ (t : E) - 1 ∈ lattice E (j : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simpa using mem_unitFiltration_succ_iff_sub_mem_lattice E k t

/-- Field units meet the positive Iwahori layer in the corresponding
term of the principal unit filtration. -/
theorem embUnit_mem_U_iff (t : Eˣ) :
    embUnit F E hdeg hres pi hpi t ∈ U F (h : ℤ) (by exact_mod_cast hh) ↔ t ∈ unitFiltration E h := by
  rw [mem_U, embUnit_val, unit_mem_iff E t h hh, ← emb_mem_iff F E hdeg hres pi hpi,
    map_sub, map_one]

include hchar in
/-- The sum-zero condition imposes no extra restriction on field units. -/
theorem embUnit_mem_planeGroup_iff (t : Eˣ) :
    embUnit F E hdeg hres pi hpi t ∈ planeGroup F E hdeg hres pi hpi h hh ↔
      t ∈ unitFiltration E h := by
  rw [← embUnit_mem_U_iff F E hdeg hres pi hpi h hh t]
  exact ⟨fun hg => K_le_U F _ _ _ _ hg, fun hg =>
    emb_mem_K F E hdeg hres pi hpi hchar h hh _ (t : E) hg (embUnit_val F E hdeg hres pi hpi t)⟩

include hψ hchar in
private theorem phase_of_trace_mem (B : Mat F) (g : Group3 F)
    (ht : (B * (g.val - 1) ^ 2).trace ∈ lattice F 1) :
    IwahoriQuadraticCharacter.phase F ψ B g = ψ.character (B * (g.val - 1)).trace := by
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have he : ψ.character (-((B * (g.val - 1) ^ 2).trace / 2)) = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    apply neg_mem_lattice F
    rw [div_mem_lattice_iff F 2 _ 0 1 h2, zero_add]
    exact ht
  rw [IwahoriQuadraticCharacter.phase, sub_eq_add_neg, ContinuousAddChar.map_add_eq_mul,
    he, mul_one]

include hψ hchar hh hβ in
/-- The next positive Iwahori layer kills the quadratic term. -/
theorem phase_deep (g : Group3 F) (hg : g ∈ U F ((h : ℤ) + 1) (by omega)) :
    IwahoriQuadraticCharacter.phase F ψ (emb F E hdeg hres pi hpi β) g =
      ψ.character (emb F E hdeg hres pi hpi β * (g.val - 1)).trace := by
  apply phase_of_trace_mem F ψ hψ hchar
  have hB : InIwahoriPower F (-((2 * h : ℕ) : ℤ)) (emb F E hdeg hres pi hpi β) :=
    (emb_mem_iff F E hdeg hres pi hpi _ _).mpr ((mem_lattice E).mpr hβ.ge)
  have hX := (mem_U F _ _ g).mp hg
  rw [pow_two]
  exact lattice_antitone F (by omega) (IwahoriTraceDual.trace_mem F
    (IwahoriTraceDual.mul_mem F hB (IwahoriTraceDual.mul_mem F hX hX)))

include hψ hchar hh hβ in
/-- For an embedded principal unit the quadratic argument is already an
integral field element. The trace of that element is in the maximal ideal. -/
theorem phase_field (t : Eˣ) (ht : t ∈ unitFiltration E h) :
    IwahoriQuadraticCharacter.phase F ψ (emb F E hdeg hres pi hpi β)
        (embUnit F E hdeg hres pi hpi t) =
      ψ.character (emb F E hdeg hres pi hpi β *
        ((embUnit F E hdeg hres pi hpi t).val - 1)).trace := by
  apply phase_of_trace_mem F ψ hψ hchar
  rw [embUnit_val, ← map_one (emb F E hdeg hres pi hpi), ← map_sub, ← map_pow, ← map_mul,
    trace_emb]
  apply CubicWildDifferent.trace_integral F E hdeg hres hchar pi hpi
  have hB : β ∈ lattice E (-((2 * h : ℕ) : ℤ)) := (mem_lattice E).mpr hβ.ge
  have hX := (unit_mem_iff E t h hh).mp ht
  rw [pow_two]
  exact lattice_antitone E (by omega) (mul_mem_lattice E hB (mul_mem_lattice E hX hX))

include hψ hchar hh hβ in
/-- The character agrees with the field trace formula on the intersection. -/
theorem phase_field_trace (t : Eˣ) (ht : t ∈ unitFiltration E h) :
    IwahoriQuadraticCharacter.phase F ψ (emb F E hdeg hres pi hpi β)
        (embUnit F E hdeg hres pi hpi t) =
      ψ.character (Algebra.trace F E (β * ((t : E) - 1))) := by
  rw [phase_field F E hdeg hres pi hpi ψ hψ hchar h hh β hβ t ht,
    embUnit_val, ← map_one (emb F E hdeg hres pi hpi), ← map_sub, ← map_mul, trace_emb]

end GL3LLC.IwahoriPlaneField
