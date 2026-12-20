import GL3LLC.AffineTransport

/-!
# Bounding geometric fibers by module generators

Distinct algebra homomorphisms into a field remain linearly independent
after evaluation on any finite generating set for the source module.
-/

namespace GL3LLC.AffineEtale

section Generators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (Ω : Type*) [Field Ω] [Algebra R Ω] {N : ℕ}
  (b : Fin N → S) (hb : ∀ a : S, ∃ c : Fin N → R, a = ∑ i, algebraMap R S (c i) * b i)

include hb

theorem linearIndependent_on_generators :
    LinearIndependent Ω (fun f : S →ₐ[R] Ω => fun i => f (b i)) := by
  choose c hc using hb
  let reconstruct : (Fin N → Ω) →ₗ[Ω] (S → Ω) :=
    { toFun := fun u a => ∑ i, algebraMap R Ω (c a i) * u i
      map_add' := fun u v => by
        funext a
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t u => by
        funext a
        simp [Finset.mul_sum, mul_left_comm] }
  apply LinearIndependent.of_comp reconstruct
  let j : (S →ₐ[R] Ω) → (S →* Ω) := fun f => f.toRingHom.toMonoidHom
  have hj : Function.Injective j := fun _ _ h => AlgHom.ext (fun a => DFunLike.congr_fun h a)
  have hrec : (reconstruct ∘ fun f : S →ₐ[R] Ω => fun i => f (b i)) =
      fun f => (j f : S → Ω) := by
    funext f a
    change (∑ i, algebraMap R Ω (c a i) * f (b i)) = f a
    conv_rhs => rw [hc a, map_sum]
    simp only [map_mul, AlgHom.commutes]
  rw [hrec]
  exact (linearIndependent_monoidHom S Ω).comp j hj

theorem algHom_card_le :
    Nat.card (S →ₐ[R] Ω) ≤ N := by
  have h := linearIndependent_on_generators Ω b hb
  letI := h.finite
  letI := Fintype.ofFinite (S →ₐ[R] Ω)
  rw [Nat.card_eq_fintype_card]
  simpa [Module.finrank_pi] using h.fintype_card_le_finrank

end Generators

theorem fiber_card_le {R : Type} [CommRing R] (x : Point R) (A : Cover R) {N : ℕ}
    (b : Fin N → A.S)
    (hb : ∀ a : A.S, ∃ c : Fin N → R, a = ∑ i, algebraMap R A.S (c i) * b i) :
    Nat.card (Fiber x A) ≤ N :=
  algHom_card_le x.Ω b hb

end GL3LLC.AffineEtale
