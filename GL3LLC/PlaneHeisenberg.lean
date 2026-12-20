import GL3LLC.PlaneEigenvector
import GL3LLC.CompactLineCriterion

/-!
# The prescribed plane character occurs

Here K is the plane subgroup, G the extended type group, and t the
transversal in the positive layer. We work inside G so the argument
also applies before embedding it in the ambient linear group.
-/

namespace GL3LLC.PlaneEigenvector

open CompactLineCriterion CompactInducedLine

noncomputable section

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (Λ : Representation ℂ G V) (K : Subgroup G) [K.Normal] (φ : K →* ℂˣ)


private def cancel : Representation ℂ K V where
  toFun k := (φ k : ℂ)⁻¹ • Λ k.val
  map_one' := by simp
  map_mul' := by
    intro k l
    simp only [map_mul, Subgroup.coe_mul, Units.val_mul, mul_inv, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    rw [mul_comm (_ : ℂ)]

private def weight (t : G) : K →* ℂ :=
  (Units.coeHom ℂ).comp ((φ.comp (MulAut.conjNormal t).toMonoidHom) / φ)

omit [K.Normal] in
private theorem cancel_eq (k l : K)
    (h : ∀ v : V, Λ (k.val * l.val⁻¹) v = (φ (k*l⁻¹) : ℂ) • v) :
    cancel Λ K φ k = cancel Λ K φ l := by
  ext v
  have he := h (Λ l.val v)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at he
  change (φ k : ℂ)⁻¹ • Λ k.val v = (φ l : ℂ)⁻¹ • Λ l.val v
  rw [he, smul_smul, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    inv_mul_cancel_left₀ (Units.ne_zero _)]

private theorem weight_mul (t : G) (k : K)
    (h : ∀ v : V, Λ (t * k.val * t⁻¹ * k.val⁻¹) v =
      (φ (conjK K t k * k⁻¹) : ℂ) • v) (v : V) :
    Λ t (cancel Λ K φ k v) = weight K φ t k • cancel Λ K φ k (Λ t v) := by
  have he := h (Λ k.val (Λ t v))
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel_right, map_mul Λ, Module.End.mul_apply] at he
  change Λ t ((φ k : ℂ)⁻¹ • Λ k.val v) =
    ((φ (conjK K t k) / φ k : ℂˣ) : ℂ) • ((φ k : ℂ)⁻¹ • Λ k.val (Λ t v))
  rw [map_smul, he, div_eq_mul_inv, map_mul, map_inv, smul_comm]

theorem occurs [Fintype ι] [Nontrivial V] (I : Subgroup G) (t : ι → G)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (hcom : ∀ i (k : K) (v : V), Λ (t i * k.val * (t i)⁻¹ * k.val⁻¹) v =
      (φ (conjK K (t i) k * k⁻¹) : ℂ) • v)
    (hsize : ∃ p : ι → K, ∀ k : K, ∃ j : ι, ∀ v : V,
      Λ (k.val * (p j).val⁻¹) v = (φ (k * (p j)⁻¹) : ℂ) • v) :
    Occurs Λ K φ := by
  obtain ⟨p, hp⟩ := hsize
  let r : ι → K →* ℂ := fun i => weight K φ (t i)
  let T : ι → V ≃ₗ[ℂ] V := fun i =>
    LinearMap.GeneralLinearGroup.toLinearEquiv (Λ.asGroupHom (t i))
  have hinj : Function.Injective r := by
    intro i j h
    apply hsep
    by_contra hnot
    obtain ⟨k, hk⟩ := hout _ hnot
    let l := conjK K (t j)⁻¹ k
    have h1 : conjK K (t j) l = k := by
      apply Subtype.ext
      change t j * ((t j)⁻¹ * k.val * ((t j)⁻¹)⁻¹) * (t j)⁻¹ = k.val
      group
    have h2 : conjK K (t i) l = conjK K (t i * (t j)⁻¹) k := by
      apply Subtype.ext
      change t i * ((t j)⁻¹ * k.val * ((t j)⁻¹)⁻¹) * (t i)⁻¹ =
        (t i * (t j)⁻¹) * k.val * (t i * (t j)⁻¹)⁻¹
      group
    have he : φ (conjK K (t i) l) / φ l = φ (conjK K (t j) l) / φ l :=
      Units.ext (DFunLike.congr_fun h l)
    rw [h1, h2] at he
    exact hk (by simpa only [div_mul_cancel] using congrArg (· * φ l) he)
  obtain ⟨v, hv, he⟩ := exists_fixed (cancel Λ K φ) r T
    (fun i k => weight_mul Λ K φ (t i) k (hcom i k)) hinj
    ⟨p, fun k => (hp k).imp (fun j hj => cancel_eq Λ K φ k (p j) hj)⟩
  refine ⟨v, hv, ?_⟩
  intro k
  have he' : (φ k : ℂ)⁻¹ • Λ k.val v = v := he k
  exact (inv_smul_eq_iff₀ (Units.ne_zero (φ k))).mp he'

theorem heisenberg [Fintype ι] (I : Subgroup G) (hKI : K ≤ I) (t : ι → G)
    (hdim : Module.finrank ℂ V = Fintype.card ι)
    (hcover : ∀ g, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hinv : ∀ g ∈ I, ∀ k : K, φ (conjK K g k) = φ k)
    (hout : ∀ g ∉ I, ∃ k : K, φ (conjK K g k) ≠ φ k)
    (hcom : ∀ i (k : K) (v : V), Λ (t i * k.val * (t i)⁻¹ * k.val⁻¹) v =
      (φ (conjK K (t i) k * k⁻¹) : ℂ) • v)
    (hsize : ∃ p : ι → K, ∀ k : K, ∃ j : ι, ∀ v : V,
      Λ (k.val * (p j).val⁻¹) v = (φ (k * (p j)⁻¹) : ℂ) • v) :
    ∃ χ : I →* ℂˣ, Extends K I hKI φ χ ∧ Occurs Λ I χ ∧ IsInduced I χ Λ ∧
      ∀ χ', Extends K I hKI φ χ' → Occurs Λ I χ' → χ' = χ := by
  letI : Nonempty ι := ⟨(hcover 1).choose⟩
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Fintype.card_pos)
  obtain ⟨v, hv, hφ⟩ := occurs Λ K φ I t hsep hout hcom hsize
  exact criterion Λ K I hKI φ t hdim hcover hsep hinv hout v hv hφ

end
end GL3LLC.PlaneEigenvector
