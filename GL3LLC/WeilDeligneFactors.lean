import GL3LLC.WeilDeligne

/-!
# Standard factors and direct sums of Weil–Deligne representations

The two determinants use the restriction to the kernel of monodromy
inside inertia invariants and the induced action on its quotient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.Parameter

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An actual direct-sum identification, for both operators. -/
def Split (D A B : Parameter F) : Prop :=
  ∃ T : D.rep ≃ₗ[ℂ] (A.rep × B.rep),
    (∀ g v, T (D.rep.ρ g v) = (A.rep.ρ g (T v).1,B.rep.ρ g (T v).2)) ∧
    ∀ v, T (D.N v) = (A.N (T v).1,B.N (T v).2)

theorem Split.twist {D A B : Parameter F} (h : D.Split A B) (ν : ContinuousQuasiChar F) :
    (D.twist ν).Split (A.twist ν) (B.twist ν) := by
  obtain ⟨T,ht,hn⟩ := h
  refine ⟨T,?_,hn⟩
  intro g v
  change T ((lift F ν g : ℂ) • D.rep.ρ g v) =
    (lift F ν g : ℂ) • (A.rep.ρ g (T v).1,B.rep.ρ g (T v).2)
  rw [map_smul,ht]

theorem Split.dim_eq {D A B : Parameter F} (h : D.Split A B) :
    D.dim = A.dim + B.dim := by
  obtain ⟨T,_⟩ := h
  exact T.finrank_eq.trans Module.finrank_prod

theorem Split.det_eq {D A B : Parameter F} (h : D.Split A B) :
    D.det = A.det * B.det := by
  obtain ⟨T,ht,_⟩ := h
  apply lift_injective F
  rw [← D.det_spec, lift_mul, ← A.det_spec, ← B.det_spec]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (D.rep.ρ g) = LinearMap.det (A.rep.ρ g) * LinearMap.det (B.rep.ρ g)
  have he : T.toLinearMap ∘ₗ D.rep.ρ g ∘ₗ T.symm.toLinearMap =
      (A.rep.ρ g).prodMap (B.rep.ρ g) := by
    ext v <;> simp [ht]
  rw [← LinearMap.det_conj _ T, he, LinearMap.det_prodMap]

variable (D : Parameter F)

def inertiaKernel : Submodule ℂ (inertiaFixed F D.rep) :=
  LinearMap.ker (D.N ∘ₗ (inertiaFixed F D.rep).subtype)

theorem mem_inertiaKernel (x : inertiaFixed F D.rep) :
    x ∈ D.inertiaKernel ↔ D.N x.val = 0 := Iff.rfl

theorem stable (Φ : W F) :
    D.inertiaKernel ≤ D.inertiaKernel.comap (inertiaFixedAction F D.rep Φ) := by
  intro x hx
  change D.N (D.rep.ρ Φ x.val) = 0
  have h := D.cov Φ x.val
  rw [(D.mem_inertiaKernel x).mp hx,map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (modulus_ne_zero F Φ)

def kernelAction (Φ : W F) : Module.End ℂ D.inertiaKernel :=
  (inertiaFixedAction F D.rep Φ).restrict (D.stable Φ)

def quotientAction (Φ : W F) : Module.End ℂ ((inertiaFixed F D.rep) ⧸ D.inertiaKernel) :=
  D.inertiaKernel.mapQ D.inertiaKernel (inertiaFixedAction F D.rep Φ) (D.stable Φ)

def standardL (Φ : W F) (s : ℂ) : ℂ :=
  (LinearMap.det (1 - (residueCard F : ℂ) ^ (-s) • D.kernelAction Φ))⁻¹

def correction (Φ : W F) (s : ℂ) : ℂ :=
  LinearMap.det ((-(residueCard F : ℂ) ^ (-s)) • D.quotientAction Φ)

def eps (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  epsilon F D.rep ψ s * D.correction Φ s

end
end GL3LLC.Full.Parameter
