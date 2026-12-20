import GL3LLC.PlaneHeisenberg
import GL3LLC.PlaneDimension
import GL3LLC.CompactInductionTransitivity

/-!
# The Heisenberg criterion in an ambient group

We keep all subgroups in the same ambient group as the matrices.
The two size bounds come from the two transversals. Only the action
on commutators and on the differences in the second cover is needed.
-/

namespace GL3LLC.AmbientType

open CompactLineCriterion CompactInducedLine

noncomputable section

variable {G V W ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (K I J : Subgroup G) (hKI : K ≤ I) (hIJ : I ≤ J)
  (φ : K →* ℂˣ) (Λ : Representation ℂ J W)

def restrict (χ : I →* ℂˣ) : I.subgroupOf J →* ℂˣ :=
  χ.comp (Subgroup.subgroupOfEquivOfLe hIJ).toMonoidHom

def Contains (χ : I →* ℂˣ) : Prop :=
  Occurs Λ (I.subgroupOf J) (restrict I J hIJ χ)

def ActsBy (k : G) : Prop :=
  ∀ (hk : k ∈ K) (hj : k ∈ J) (v : W), Λ ⟨k, hj⟩ v = (φ ⟨k, hk⟩ : ℂ) • v

theorem actsBy_mul {a b : G} (ha : a ∈ K) (hb : b ∈ K)
    (hKJ : K ≤ J) (h1 : ActsBy K J φ Λ a) (h2 : ActsBy K J φ Λ b) :
    ActsBy K J φ Λ (a * b) := by
  intro _ _ v
  change Λ (⟨a, hKJ ha⟩ * ⟨b, hKJ hb⟩) v =
    (φ (⟨a, ha⟩ * ⟨b, hb⟩) : ℂ) • v
  rw [map_mul, Module.End.mul_apply, h2 hb, h1 ha, smul_smul, map_mul, Units.val_mul]

theorem model [Fintype ι] (t p : ι → G) (ht : ∀ i, t i ∈ J) (hp : ∀ i, p i ∈ K)
    (hdim : Module.finrank ℂ W = Fintype.card ι ∨
        (FiniteDimensional ℂ W ∧ Λ.IsIrreducible))
    (hcomm : ∀ a ∈ I, ∀ b ∈ I, ∃ k : K, a*b = k.val*(b*a) ∧ φ k = 1)
    (hcover : ∀ g ∈ J, ∃ z, g * (t z)⁻¹ ∈ I)
    (hsep : ∀ z w, t z * (t w)⁻¹ ∈ I → z = w)
    (hn : ∀ g ∈ J, ∀ k ∈ K, g*k*g⁻¹ ∈ K)
    (hinv : ∀ g (hg : g ∈ I) (k : K), φ ⟨g*k.val*g⁻¹, hn _ (hIJ hg) _ k.property⟩ = φ k)
    (hout : ∀ g (hg : g ∈ J), g ∉ I →
      ∃ k : K, φ ⟨g*k.val*g⁻¹, hn _ hg _ k.property⟩ ≠ φ k)
    (hcom : ∀ i, ∀ k ∈ K, ActsBy K J φ Λ (t i * k * (t i)⁻¹ * k⁻¹))
    (hsize : ∀ k ∈ K, ∃ j, ActsBy K J φ Λ (k * (p j)⁻¹)) :
    Module.finrank ℂ W = Fintype.card ι ∧
    ∃ χ : I →* ℂˣ, Extends K I hKI φ χ ∧ Contains I J hIJ Λ χ ∧
      IsInduced (I.subgroupOf J) (restrict I J hIJ χ) Λ ∧
      ∀ χ', Extends K I hKI φ χ' → Contains I J hIJ Λ χ' → χ' = χ := by
  have hKJ := hKI.trans hIJ
  let H := K.subgroupOf J
  let L := I.subgroupOf J
  letI : H.Normal := ⟨fun k hk g => hn g.val g.property k.val hk⟩
  have hHL : H ≤ L := fun _ hx => hKI hx
  let χ₀ : H →* ℂˣ := φ.comp (Subgroup.subgroupOfEquivOfLe hKJ).toMonoidHom
  let y : ι → J := fun i => ⟨t i, ht i⟩
  let z : ι → H := fun i => ⟨⟨p i, hKJ (hp i)⟩, hp i⟩
  have hinv' : ∀ g ∈ L, ∀ k : H, χ₀ (conjK H g k) = χ₀ k :=
    fun _ hg k => hinv _ hg ⟨k.val.val, k.property⟩
  have hout' : ∀ g ∉ L, ∃ k : H, χ₀ (conjK H g k) ≠ χ₀ k := by
    intro g hg
    obtain ⟨k, hk⟩ := hout _ g.property hg
    exact ⟨⟨⟨k.val, hKJ k.property⟩, k.property⟩, hk⟩
  letI : Nontrivial W := by
    rcases hdim with h | ⟨_, hi⟩
    · haveI : Nonempty ι := ⟨(hcover 1 J.one_mem).choose⟩
      exact Module.nontrivial_of_finrank_pos (by rw [h]; exact Fintype.card_pos)
    · exact PlaneEigenvector.nontrivial_of_irreducible Λ hi
  have ho := PlaneEigenvector.occurs Λ H χ₀ L y hsep hout'
      (fun i k => hcom i k.val.val k.property
        (H.mul_mem (Subgroup.Normal.conj_mem inferInstance k.val k.property (y i))
          (H.inv_mem k.property)) (hKJ (K.mul_mem (hn _ (ht i) _ k.property) (K.inv_mem k.property))))
      ⟨z, fun k => by
        obtain ⟨j, hj⟩ := hsize _ k.property
        exact ⟨j, hj (K.mul_mem k.property (K.inv_mem (hp j)))
          (J.mul_mem k.val.property (J.inv_mem (hKJ (hp j))))⟩⟩
  have hd : Module.finrank ℂ W = Fintype.card ι := by
    rcases hdim with h | ⟨hf, hirr⟩
    · exact h
    letI := hf
    apply PlaneEigenvector.dimension Λ H χ₀ L y hirr
      (fun g => hcover _ g.property) hsep hinv' hout' _ ho
    intro a ha b hb
    obtain ⟨k, he, hv⟩ := hcomm a.val ha b.val hb
    exact ⟨⟨⟨k.val, hKJ k.property⟩, k.property⟩, Subtype.ext he, hv⟩
  refine ⟨hd, ?_⟩
  obtain ⟨v, hv, hφ⟩ := ho
  obtain ⟨χ, he, hocc, hind, hu⟩ :=
    criterion Λ H L hHL χ₀ y hd (fun g => hcover _ g.property) hsep hinv' hout' v hv hφ
  let χ' := χ.comp (Subgroup.subgroupOfEquivOfLe hIJ).symm.toMonoidHom
  have heq : restrict I J hIJ χ' = χ := by
    ext k
    rfl
  refine ⟨χ', ?_, ?_, ?_, ?_⟩
  · intro k
    exact he ⟨⟨k.val, hKJ k.property⟩, k.property⟩
  · unfold Contains
    rw [heq]
    exact hocc
  · rw [heq]
    exact hind
  · intro τ hτ hτ'
    have h := hu (restrict I J hIJ τ)
      (fun k => hτ ⟨k.val.val, k.property⟩) hτ'
    apply MonoidHom.ext
    intro i
    exact DFunLike.congr_fun h ⟨⟨i.val, hIJ i.property⟩, i.property⟩

end
end GL3LLC.AmbientType
