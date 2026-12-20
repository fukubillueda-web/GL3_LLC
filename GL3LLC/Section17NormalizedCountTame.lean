import GL3LLC.Section17NormalizedCountArithmetic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace GL3LLC

universe u v w z

section TameFields

variable {K : Type u} [CommGroup K] [Fintype K]

/-- The subgroup of `r`-th powers in the residue-unit group. -/
def rthPowerSubgroup (r : Nat) : Subgroup K where
  carrier := {x | ∃ y : K, y ^ r = x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨x', hx'⟩ ⟨y', hy'⟩
    refine ⟨x' * y', ?_⟩
    rw [mul_pow, hx', hy']
  inv_mem' := by
    rintro x ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    rw [inv_pow, hy]

variable (q m r : Nat)

/--
The concrete finite data behind the tame-character part of the manuscript.
`fields` is explicitly parameterized by `kˣ/(kˣ)^r`; no count of normalized
representations is present here.
-/
structure TameRamifiedCharacterData where
  fields : Type v
  fields_fintype : Fintype fields
  field_parameterization :
    fields ≃ K ⧸ rthPowerSubgroup r
  parameter_quotient_fintype : Fintype (K ⧸ rthPowerSubgroup r)
  parameter_quotient_card :
    Fintype.card (K ⧸ rthPowerSubgroup r) = Nat.gcd r (q - 1)
  residue_unit_card : Fintype.card K = q - 1
  automorphisms : fields → Type w
  automorphism_group : ∀ E, Group (automorphisms E)
  automorphism_fintype : ∀ E, Fintype (automorphisms E)
  automorphism_card :
    ∀ E, Fintype.card (automorphisms E) = Nat.gcd r (q - 1)
  exact_characters : fields → Type z
  exact_character_fintype : ∀ E, Fintype (exact_characters E)
  all_unit_characters : fields → Type z
  all_unit_character_fintype : ∀ E, Fintype (all_unit_characters E)
  lower_unit_characters : fields → Type z
  lower_unit_character_fintype : ∀ E, Fintype (lower_unit_characters E)
  all_character_parameterization :
    ∀ E, all_unit_characters E ≃ Fin (q - 1) × Fin (q ^ m)
  lower_character_parameterization :
    ∀ E, lower_unit_characters E ≃ Fin (q - 1) × Fin (q ^ (m - 1))
  exact_character_decomposition :
    ∀ E, exact_characters E ⊕ lower_unit_characters E ≃ all_unit_characters E
  action : ∀ E,
    letI := automorphism_group E
    MulAction (automorphisms E) (exact_characters E)
  orbit_fintype : ∀ E,
    letI := automorphism_group E
    letI := action E
    Fintype (Quotient (MulAction.orbitRel (automorphisms E)
      (exact_characters E)))
  distinct_conjugates : ∀ E,
    letI := automorphism_group E
    letI := action E
    ∀ (x : exact_characters E), MulAction.stabilizer (automorphisms E) x = ⊥

namespace TameRamifiedCharacterData

/-- The actual orbit quotient, with the group and action carried by D. -/
def orbitType (D : TameRamifiedCharacterData (K := K) q m r) (E : D.fields) : Type z :=
  letI := D.automorphism_group E
  letI := D.action E
  Quotient (MulAction.orbitRel (D.automorphisms E) (D.exact_characters E))

@[reducible] noncomputable def orbitTypeFintype
    (D : TameRamifiedCharacterData (K := K) q m r) (E : D.fields) :
    Fintype (orbitType q m r D E) := by
  dsimp [orbitType]
  letI := D.automorphism_group E
  letI := D.action E
  exact D.orbit_fintype E

theorem field_count (D : TameRamifiedCharacterData (K := K) q m r) :
    @Fintype.card D.fields D.fields_fintype = Nat.gcd r (q - 1) := by
  letI := D.fields_fintype
  letI := D.parameter_quotient_fintype
  rw [Fintype.card_congr D.field_parameterization,
    D.parameter_quotient_card]

theorem exact_character_count (D : TameRamifiedCharacterData (K := K) q m r)
    (hm : 0 < m) (hq : 1 < q) (E : D.fields) :
    @Fintype.card (D.exact_characters E) (D.exact_character_fintype E) =
      (q - 1) ^ 2 * q ^ (m - 1) := by
  letI := D.exact_character_fintype E
  letI := D.all_unit_character_fintype E
  letI := D.lower_unit_character_fintype E
  exact exact_swan_unit_character_count hm hq
    (D.all_character_parameterization E)
    (D.lower_character_parameterization E)
    (D.exact_character_decomposition E)

theorem orbit_count_per_field (D : TameRamifiedCharacterData (K := K) q m r)
    (hm : 0 < m) (hq : 1 < q) (E : D.fields) :
    @Fintype.card (orbitType q m r D E) (orbitTypeFintype q m r D E) =
      ((q - 1) ^ 2 * q ^ (m - 1)) / Nat.gcd r (q - 1) := by
  letI := D.automorphism_group E
  letI := D.automorphism_fintype E
  letI := D.exact_character_fintype E
  letI := D.action E
  letI := D.orbit_fintype E
  change Fintype.card
      (Quotient (MulAction.orbitRel (D.automorphisms E)
        (D.exact_characters E))) =
    ((q - 1) ^ 2 * q ^ (m - 1)) / Nat.gcd r (q - 1)
  have hprod :
      Fintype.card (D.exact_characters E) =
        Fintype.card
            (Quotient (MulAction.orbitRel (D.automorphisms E)
              (D.exact_characters E))) *
          Fintype.card (D.automorphisms E) := by
    simpa only [Fintype.card_prod] using
      Fintype.card_congr
        (MulAction.selfEquivOrbitsQuotientProd (D.distinct_conjugates E))
  have hexact := exact_character_count q m r D hm hq E
  rw [hexact, D.automorphism_card E] at hprod
  let g := Nat.gcd r (q - 1)
  let N := (q - 1) ^ 2 * q ^ (m - 1)
  have hg : 0 < g :=
    Nat.gcd_pos_of_pos_right r (Nat.sub_pos_of_lt hq)
  have hgdiv : g ∣ N := by
    rw [show N = Fintype.card
        (Quotient (MulAction.orbitRel (D.automorphisms E)
          (D.exact_characters E))) * g by
      simpa [N, g] using hprod]
    exact dvd_mul_left _ _
  have hdiv : N / g =
      Fintype.card
        (Quotient (MulAction.orbitRel (D.automorphisms E)
          (D.exact_characters E))) :=
    (Nat.div_eq_iff_eq_mul_left hg hgdiv).2 (by simpa [N, g] using hprod)
  simpa [N, g] using hdiv.symm

/-- The total number of tame-field/unramified-twist orbit pairs. -/
noncomputable def totalOrbitCount
    (D : TameRamifiedCharacterData (K := K) q m r) : Nat :=
  letI := D.fields_fintype
  ∑ E : D.fields,
    @Fintype.card (orbitType q m r D E) (orbitTypeFintype q m r D E)

theorem unramified_twist_orbit_count
    (D : TameRamifiedCharacterData (K := K) q m r)
    (hm : 0 < m) (hq : 1 < q) :
    totalOrbitCount q m r D = (q - 1) ^ 2 * q ^ (m - 1) := by
  letI := D.fields_fintype
  unfold totalOrbitCount
  simp_rw [orbit_count_per_field q m r D hm hq]
  rw [Finset.sum_const, Finset.card_univ]
  have hfield :
      Fintype.card D.fields = Nat.gcd r (q - 1) := by
    simpa using field_count q m r D
  rw [hfield]
  let g := Nat.gcd r (q - 1)
  let N := (q - 1) ^ 2 * q ^ (m - 1)
  have hgdiv0 : g ∣ q - 1 := Nat.gcd_dvd_right r (q - 1)
  obtain ⟨a, ha⟩ := hgdiv0
  have hgdiv : g ∣ N := by
    refine ⟨a * (q - 1) * q ^ (m - 1), ?_⟩
    dsimp only [N, g]
    calc
      (q - 1) ^ 2 * q ^ (m - 1) =
          (q - 1) * ((q - 1) * q ^ (m - 1)) := by ring
      _ = (Nat.gcd r (q - 1) * a) * ((q - 1) * q ^ (m - 1)) :=
        congrArg (fun x => x * ((q - 1) * q ^ (m - 1))) ha
      _ = Nat.gcd r (q - 1) *
          (a * (q - 1) * q ^ (m - 1)) := by ring
  simpa [N, g] using Nat.mul_div_cancel' hgdiv

end TameRamifiedCharacterData

end TameFields

end GL3LLC
