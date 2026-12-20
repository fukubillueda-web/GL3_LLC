import GL3LLC.Section17NormalizedCountTame
import Mathlib.Tactic

/-!
# Section 17: the manuscript-new normalized count

The arithmetic and tame-orbit layers are split into production modules so
Lean can cache them independently.  This file contains only determinant
normalization, Fourier orbit comparison, and the prime-cubic final count.
-/

namespace GL3LLC

universe u v w z

section Normalization

/-- A finite family of unramified-twist orbits and normalized representatives.
The map `twist_normalized` is the three cube-root choices for determinant one.
Its injectivity is precisely the manuscript's no-nontrivial-unramified-self-
twist input; its surjectivity is the normalization existence statement. -/
structure DeterminantNormalizedRepresentatives (Orbit : Type u)
    (Normalized : Type v) where
  orbit_fintype : Fintype Orbit
  normalized_fintype : Fintype Normalized
  orbit_of : Normalized → Orbit
  cube_roots : Orbit → Type w
  cube_root_fintype : ∀ o, Fintype (cube_roots o)
  cube_root_card : ∀ o, Fintype.card (cube_roots o) = 3
  twist_normalized : ∀ o, cube_roots o → Normalized
  twist_has_orbit : ∀ o z, orbit_of (twist_normalized o z) = o
  no_nontrivial_unramified_self_twist :
    ∀ o z₁ z₂, twist_normalized o z₁ = twist_normalized o z₂ → z₁ = z₂
  every_normalized_is_a_twist :
    ∀ n, ∃ z, twist_normalized (orbit_of n) z = n

namespace DeterminantNormalizedRepresentatives

variable {Orbit : Type u} {Normalized : Type v}

noncomputable def normalized_fiber_equiv
    (D : DeterminantNormalizedRepresentatives Orbit Normalized)
    (o : Orbit) :
    {n : Normalized // D.orbit_of n = o} ≃ D.cube_roots o := by
  let f : D.cube_roots o → {n : Normalized // D.orbit_of n = o} :=
    fun z => ⟨D.twist_normalized o z, D.twist_has_orbit o z⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z₁ z₂ h
      exact D.no_nontrivial_unramified_self_twist o z₁ z₂
        (congrArg Subtype.val h)
    · rintro ⟨n, hn⟩
      subst o
      obtain ⟨z, hz⟩ := D.every_normalized_is_a_twist n
      refine ⟨z, ?_⟩
      apply Subtype.ext
      exact hz
  exact (Equiv.ofBijective f hf).symm

theorem normalized_card
    (D : DeterminantNormalizedRepresentatives Orbit Normalized) :
    @Fintype.card Normalized D.normalized_fintype =
      3 * @Fintype.card Orbit D.orbit_fintype := by
  classical
  letI := D.orbit_fintype
  letI := D.normalized_fintype
  letI : ∀ o, Fintype (D.cube_roots o) := D.cube_root_fintype
  have hsum :
      Fintype.card Normalized =
        Fintype.card (Σ o : Orbit, {n : Normalized // D.orbit_of n = o}) := by
    let f : Normalized → Σ o : Orbit, {n : Normalized // D.orbit_of n = o} :=
      fun n => ⟨D.orbit_of n, ⟨n, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro n₁ n₂ h
        exact congrArg (fun s => s.2.1) h
      · rintro ⟨o, n, hn⟩
        refine ⟨n, ?_⟩
        subst o
        rfl
    exact Fintype.card_congr (Equiv.ofBijective f hf)
  rw [hsum, Fintype.card_sigma]
  have hfiber : ∀ o : Orbit,
      Fintype.card {n : Normalized // D.orbit_of n = o} = 3 := by
    intro o
    rw [Fintype.card_congr (D.normalized_fiber_equiv o), D.cube_root_card]
  simp_rw [hfiber]
  simp [Nat.mul_comm]

end DeterminantNormalizedRepresentatives

end Normalization

section FourierComparison

/-- The exact equal-characteristic Fourier input used in the manuscript:
Fourier gives an equivalence of the unramified-twist orbit carriers. -/
structure LocalFourierOrbitEquivalence (WeilOrbit : Type u)
    (AutomorphicOrbit : Type v) where
  weil_fintype : Fintype WeilOrbit
  automorphic_fintype : Fintype AutomorphicOrbit
  orbit_equivalence : WeilOrbit ≃ AutomorphicOrbit

theorem normalized_count_of_fourier_orbit_equivalence
    {WeilOrbit : Type u} {AutomorphicOrbit : Type v}
    {WeilNormalized : Type w} {AutomorphicNormalized : Type z}
    (F : LocalFourierOrbitEquivalence WeilOrbit AutomorphicOrbit)
    (W : DeterminantNormalizedRepresentatives WeilOrbit WeilNormalized)
    (A : DeterminantNormalizedRepresentatives AutomorphicOrbit
      AutomorphicNormalized) :
    @Fintype.card WeilNormalized W.normalized_fintype =
      @Fintype.card AutomorphicNormalized A.normalized_fintype := by
  letI := W.orbit_fintype
  letI := A.orbit_fintype
  letI := W.normalized_fintype
  letI := A.normalized_fintype
  have hOrbit : Fintype.card WeilOrbit = Fintype.card AutomorphicOrbit :=
    Fintype.card_congr F.orbit_equivalence
  rw [W.normalized_card, A.normalized_card, hOrbit]

end FourierComparison

section PrimeCubicCount

variable {K : Type u} [CommGroup K] [Fintype K]
variable {q m : Nat}
variable (D : TameRamifiedCharacterData (K := K) q m 3)

theorem prime_cubic_weil_orbit_count
    (hm : 0 < m) (hm3 : Nat.Coprime m 3) (hq : 1 < q) :
    TameRamifiedCharacterData.totalOrbitCount q m 3 D =
      (q - 1) ^ 2 * q ^ (m - 1) := by
  exact TameRamifiedCharacterData.unramified_twist_orbit_count q m 3 D hm hq

end PrimeCubicCount


end GL3LLC
