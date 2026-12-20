import GL3LLC.CyclicRestriction
import GL3LLC.SelfTwist

/-!
# Irreducibility under restriction through a cyclic quotient of coprime order

A self-twist through a cyclic quotient has order dividing both the dimension
and the order of the quotient. This gives the representation-theoretic step
from inertia to wild inertia in `lem:general-inertia`.
-/

namespace GL3LLC.CyclicRestriction

variable {G : Type} [Group G]

/-- A lift of the generator whose power lands in the subgroup suffices,
provided the exponent is coprime to the dimension. -/
theorem irreducible_of_coprime_generator (V : FDRep ℂ G) (N : Subgroup G) [N.Normal]
    (hfinite : Set.Finite (V.ρ '' (N : Set G)))
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (t : G) (r : ℕ) (hcop : r.Coprime (Module.finrank ℂ V)) (hpow : t ^ r ∈ N)
    (ht : ∀ g : G, ∃ z : ℤ, ∃ n ∈ N, g = t ^ z * n)
    (U : Submodule ℂ V) (hU : ∀ n ∈ N, ∀ v ∈ U, V.ρ n v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_contra! h
  obtain ⟨ψ, hne, hN, hiso⟩ := exists_self_twist V N hfinite t ht hV U hU h.1 h.2
  have hr : ψ t ^ r = 1 := by rw [← map_pow, hN _ hpow]
  have hd : ψ t ^ Module.finrank ℂ V = 1 := by
    rw [← MonoidHom.pow_apply, SelfTwist.pow_finrank V ψ hiso, MonoidHom.one_apply]
  apply hne
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr) (orderOf_dvd_of_pow_eq_one hd)

/-- For finite-image representations it is enough to control cyclic quotients
which kill both the prescribed normal subgroup and the representation kernel. -/
theorem irreducible_of_coprime_quotients (V : FDRep ℂ G) (P : Subgroup G) [P.Normal]
    (hfinite : Set.Finite (Set.range V.ρ))
    (hV : ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → V.ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hy : ∀ N : Subgroup G, N.Normal → P ≤ N → (∀ g, V.ρ g = 1 → g ∈ N) →
      ∃ t : G, ∃ r : ℕ, r.Coprime (Module.finrank ℂ V) ∧ t ^ r ∈ N ∧
        ∀ g : G, ∃ z : ℤ, ∃ n ∈ N, g = t ^ z * n)
    (U : Submodule ℂ V) (hU : ∀ p ∈ P, ∀ v ∈ U, V.ρ p v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let N := P ⊔ V.ρ.ker
  have hker : V.ρ.ker ≤ N := le_sup_right
  obtain ⟨t, r, hcop, hpow, ht⟩ := hy N inferInstance le_sup_left
    (fun _ hg => hker (MonoidHom.mem_ker.mpr hg))
  refine irreducible_of_coprime_generator V N (hfinite.subset (Set.image_subset_range _ _))
    hV t r hcop hpow ht U ?_
  intro n hn v hv
  obtain ⟨p, hp, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hn
  rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]
  exact hU p hp v hv

end GL3LLC.CyclicRestriction
