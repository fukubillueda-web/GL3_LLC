import GL3LLC.Section17NormalizedCountCompletion

/-!
# Exact literature interfaces for the Section 17 count

The manuscript cites Koch and Laumon for two different inputs.  This file
keeps those inputs separate from the manuscript-owned comparison with the
automorphic carrier.  The declarations below are interfaces to the cited
results, not re-proofs of them and not conclusions about `SupercuspidalGL3`.
-/

namespace GL3LLC

universe u v w

/-! Koch's input is the finite normalized Weil carrier and its numerical count.
The carrier is abstract because the Weil category is intentionally not
formalized in this project. -/
structure Koch80SemNormalizedCarrier (WeilCarrier : Type u) where
  q : Nat
  m : Nat
  positive_conductor : 0 < m
  prime_to_three : Nat.Coprime m 3
  carrierFintype : Fintype WeilCarrier
  normalized_card : @Fintype.card WeilCarrier carrierFintype =
    3 * (q - 1) ^ 2 * q ^ (m - 1)

theorem Koch80SemNormalizedCarrier.card
    {WeilCarrier : Type u}
    (D : Koch80SemNormalizedCarrier WeilCarrier) :
    @Fintype.card WeilCarrier D.carrierFintype =
      3 * (D.q - 1) ^ 2 * D.q ^ (D.m - 1) :=
  D.normalized_card

/-! Laumon's input is an orbit equivalence, together with the two pieces of
data used in the cited equal-characteristic statement: compatibility with
unramified twisting and the displayed Swan transformation. -/
structure Laumon87FourierOrbitInput
    (WeilOrbit : Type u) (AutomorphicOrbit : Type v) where
  Twist : Type w
  weilAct : WeilOrbit → Twist → WeilOrbit
  automorphicAct : AutomorphicOrbit → Twist → AutomorphicOrbit
  weil_fintype : Fintype WeilOrbit
  automorphic_fintype : Fintype AutomorphicOrbit
  orbitEquivalence : WeilOrbit ≃ AutomorphicOrbit
  twist_equivariant : ∀ (x : WeilOrbit) (χ : Twist),
    orbitEquivalence (weilAct x χ) =
      automorphicAct (orbitEquivalence x) χ
  m : Nat
  weilSwan : WeilOrbit → Nat
  automorphicSwan : AutomorphicOrbit → Nat
  weil_swan_is_m : ∀ x, weilSwan x = m
  automorphic_swan_transform : ∀ x,
    automorphicSwan (orbitEquivalence x) = Int.natAbs ((m : Int) - 3)

def Laumon87FourierOrbitInput.toLocalFourierOrbitEquivalence
    {WeilOrbit : Type u} {AutomorphicOrbit : Type v}
    (D : Laumon87FourierOrbitInput WeilOrbit AutomorphicOrbit) :
    LocalFourierOrbitEquivalence WeilOrbit AutomorphicOrbit :=
  { weil_fintype := D.weil_fintype
    automorphic_fintype := D.automorphic_fintype
    orbit_equivalence := D.orbitEquivalence }

end GL3LLC
