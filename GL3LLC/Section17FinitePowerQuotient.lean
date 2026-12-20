import GL3LLC.Section17NormalizedCountTame
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

namespace GL3LLC

/-!
# The residue-unit power quotient

The tame finite-carrier interface uses the quotient of the residue-unit group
by its `r`-th powers.  This file proves the elementary cardinality formula
from cyclicity of the finite residue-unit group.  It does not construct the
finite carrier of representations or any local Langlands datum.
-/

variable {K : Type*} [CommGroup K] [Fintype K]

theorem rthPowerSubgroup_eq_powMonoidHom_range (r : Nat) :
    rthPowerSubgroup r = (powMonoidHom r : K →* K).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

theorem finite_power_quotient_card_of_cyclic
    [IsCyclic K] (r : Nat) (hquot : Fintype (K ⧸ rthPowerSubgroup r)) :
    @Fintype.card (K ⧸ rthPowerSubgroup r) hquot =
      Nat.gcd r (Fintype.card K) := by
  letI := hquot
  have hindex :
      (rthPowerSubgroup (K := K) r).index =
        Nat.gcd (Nat.card K) r := by
    rw [rthPowerSubgroup_eq_powMonoidHom_range r]
    exact IsCyclic.index_powMonoidHom_range K r
  have hcard :
      Nat.card (K ⧸ rthPowerSubgroup r) =
        Nat.gcd (Nat.card K) r := by
    rw [← (rthPowerSubgroup (K := K) r).index_eq_card, hindex]
  simpa [Nat.card_eq_fintype_card, Nat.gcd_comm] using hcard

theorem finite_field_units_power_quotient_card
    {k : Type*} [Field k] [Fintype k] (r : Nat) :
    Nat.card (kˣ ⧸ rthPowerSubgroup (K := kˣ) r) =
      Nat.gcd r (Fintype.card k - 1) := by
  classical
  letI : Fintype kˣ := Fintype.ofFinite kˣ
  letI : IsCyclic kˣ := by infer_instance
  letI : Fintype (kˣ ⧸ rthPowerSubgroup (K := kˣ) r) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  have h := finite_power_quotient_card_of_cyclic (K := kˣ) r
    (inferInstance : Fintype (kˣ ⧸ rthPowerSubgroup (K := kˣ) r))
  calc
    Nat.card (kˣ ⧸ rthPowerSubgroup (K := kˣ) r) =
        Nat.gcd r (Nat.card kˣ) := by
      simpa [Nat.card_eq_fintype_card, Nat.gcd_comm] using h
    _ = Nat.gcd r (Fintype.card k - 1) := by
      rw [Nat.card_units, Nat.card_eq_fintype_card]

theorem TameRamifiedCharacterData.parameter_quotient_card_of_cyclic
    {q m r : Nat} (D : TameRamifiedCharacterData (K := K) q m r)
    [IsCyclic K] :
    @Fintype.card (K ⧸ rthPowerSubgroup r) D.parameter_quotient_fintype =
      Nat.gcd r (q - 1) := by
  have h := finite_power_quotient_card_of_cyclic (K := K) r
    D.parameter_quotient_fintype
  simpa [D.residue_unit_card] using h

theorem TameRamifiedCharacterData.field_count_of_cyclic
    {q m r : Nat} (D : TameRamifiedCharacterData (K := K) q m r)
    [IsCyclic K] :
    @Fintype.card D.fields D.fields_fintype = Nat.gcd r (q - 1) := by
  letI := D.fields_fintype
  letI := D.parameter_quotient_fintype
  rw [Fintype.card_congr D.field_parameterization]
  exact D.parameter_quotient_card_of_cyclic

end GL3LLC
