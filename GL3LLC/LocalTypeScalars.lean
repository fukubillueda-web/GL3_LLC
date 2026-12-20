import GL3LLC.LocalMaximalTypes

/-!
# Scalar choices in the local type classification

Glue the centralizer scalar and the inflated finite representation
before compact induction. The argument only requires agreement on the
intersection. An element of Eˣ need not commute with the principal
subgroup. Its conjugation preserves that subgroup by E-purity.
-/

open LanglandsFirstMainLemma
namespace GL3LLC.LocalTypes
open GodementJacquet LocalUnram VectorInduction Section17Supercuspidal Section17ClassicalDepth
noncomputable section

section Glue
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {Z U J : Subgroup G} (χ : Z →* ℂˣ) (ρ : Representation ℂ U V)

theorem glue (factor : ∀ j : J, ∃ (z : Z) (u : U), j.val = z.val * u.val)
    (swap : ∀ (u : U) (z : Z), ∃ v : U, u.val*z.val = z.val*v.val ∧ ρ u = ρ v)
    (agree : ∀ (z : Z) (u : U), z.val = u.val → ρ u = (χ z : ℂ) • (1 : Module.End ℂ V)) :
    ∃! δ : Representation ℂ J V, ∀ (j : J) (z : Z) (u : U),
      j.val = z.val * u.val → δ j = (χ z : ℂ) • ρ u := by
  choose a b hb using factor
  let f (j : J) := (χ (a j) : ℂ) • ρ (b j)
  have h (j : J) (z : Z) (u : U) (he : j.val = z.val*u.val) : f j = (χ z : ℂ) • ρ u := by
    have e : (z⁻¹ * a j).val = (u * (b j)⁻¹).val := by
      change z.val⁻¹ * (a j).val = u.val * (b j).val⁻¹
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← he,hb,mul_inv_cancel_right]
    have hρ := agree _ _ e
    have heq := congrArg (fun x => x * ρ (b j)) hρ
    rw [← map_mul,inv_mul_cancel_right,smul_mul_assoc,one_mul] at heq
    rw [heq,smul_smul,← Units.val_mul,← map_mul,mul_inv_cancel_left]
  have h1 : f 1 = 1 := by simpa using h 1 1 1 (by simp)
  have hm (i j : J) : f (i*j) = f i * f j := by
    obtain ⟨u,hu,he⟩ := swap (b i) (a j)
    rw [h (i*j) (a i*a j) (u*b j) (by
      rw [Subgroup.coe_mul, hb i, hb j,Subgroup.coe_mul,Subgroup.coe_mul]
      simp only [mul_assoc,← mul_assoc (b i).val (a j).val,hu])]
    unfold f
    rw [map_mul,map_mul,Units.val_mul,he,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact ⟨{toFun := f, map_one' := h1, map_mul' := hm},h,
    fun δ hδ => MonoidHom.ext fun j => hδ j (a j) (b j) (hb j)⟩

end Glue

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (ψ : LocalAddCharData F) (hc : ψ.conductor = -1)

namespace Stratum
variable (D : Stratum F) (hs : D.simple ψ) (r : D.J₀ →* D.ResGroup) (hr : D.Reduction r)
  (σ : FDRep ℂ D.ResGroup) (χ : D.Z →* ℂˣ)

include hc hs hr in
theorem scalar_extension (agree : ∀ (z : D.Z) (u : D.J₀), z.val = u.val →
    σ.ρ (r u) = (χ z : ℂ) • (1 : Module.End ℂ σ)) :
    ∃! δ : Representation ℂ D.J σ,
      (∀ u : D.J₀, δ (Subgroup.inclusion (show D.J₀ ≤ D.J from inf_le_left) u) = σ.ρ (r u)) ∧
      ∀ (j : D.J) (z : D.Z) (u : D.J₀), j.val = z.val*u.val →
        δ j = (χ z : ℂ) • σ.ρ (r u) := by
  obtain ⟨_,hp,hu,hJ,_⟩ := D.groups ψ hc hs
  have hz : D.Z ≤ D.J := fun z h => (hJ z).mpr ⟨⟨z,h⟩,1,1,by simp⟩
  have fac (j : D.J) : ∃ (z : D.Z) (u : D.J₀), j.val = z.val*u.val := by
    obtain ⟨z,u,v,e⟩ := (hJ _).mp j.property
    exact ⟨z,⟨_,D.J₀.mul_mem (hu u.property) (hp v.property)⟩,e.trans (mul_assoc _ _ _)⟩
  let ρ : Representation ℂ D.J₀ σ := σ.ρ.comp r
  have swap (u : D.J₀) (z : D.Z) : ∃ v : D.J₀, u.val*z.val = z.val*v.val ∧ ρ u = ρ v := by
    obtain ⟨b,hb,he⟩ := hr.2 (r u)
    let a := b⁻¹ * u
    have ha : a.val ∈ D.P := (hr.1 _).mp (by rw [show a = b⁻¹ * u from rfl,map_mul,map_inv,he,inv_mul_cancel])
    have hw : z.val⁻¹ * a.val * z.val ∈ D.P :=
      ⟨D.J.mul_mem (D.J.mul_mem (D.J.inv_mem (hz z.property)) ha.1) (hz z.property),
        D.pure _ z.property _ ha.2⟩
    let v : D.J₀ := ⟨_,hp hw⟩
    have hv : r v = 1 := (hr.1 _).mpr hw
    have hcomm : z.val * b.val = b.val * z.val :=
      Subgroup.mem_centralizer_iff.mp hb.1 _ z.property
    refine ⟨b*v,?_,?_⟩
    · change u.val*z.val = z.val*(b.val*(z.val⁻¹*a.val*z.val))
      rw [← mul_assoc z.val,hcomm,mul_assoc b.val,← mul_assoc z.val,← mul_assoc z.val,
        mul_inv_cancel,one_mul,← mul_assoc b.val,show b.val * a.val = u.val from
          congrArg Subtype.val (mul_inv_cancel_left b u)]
    · change σ.ρ (r u) = σ.ρ (r (b*v))
      rw [map_mul r,he,hv,mul_one]
  obtain ⟨δ,hδ,huq⟩ := glue χ ρ fac swap agree
  refine ⟨δ,⟨?_,hδ⟩,fun δ' h => huq δ' h.2⟩
  intro u
  simpa [ρ] using hδ (Subgroup.inclusion (show D.J₀ ≤ D.J from inf_le_left) u) 1 u
    (by simp)

end Stratum

/-- Every scalar belongs to the inducing group. The identity is
already an intertwiner on the whole group of the type. -/
theorem center_mem {n e : ℕ} {J : Subgroup (Group3 F)} {V : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Representation ℂ J V} (ht : TypeAt ψ n e Λ) (z : Fˣ) : scalar F z ∈ J := by
  obtain ⟨H,θ,h,_,w,hw,_⟩ := ht.2.2
  apply (ht.2.1 _).mp
  refine ⟨LinearMap.id,⟨w,hw⟩,?_⟩
  intro u hu h' v
  have he : (⟨scalar F z * u * (scalar F z)⁻¹,h'⟩ : J) = ⟨u,hu⟩ := by
    apply Subtype.ext
    exact (congrArg (· * (scalar F z)⁻¹) (GJ.scalar_commute F z u)).trans
      (mul_inv_cancel_right _ _)
  rw [he]
  rfl

include hc in
theorem compact_classification {n e : ℕ} {J : Subgroup (Group3 F)} {V : Type}
    [AddCommGroup V] [Module ℂ V] (Λ : Representation ℂ J V) (ht : TypeAt ψ n e Λ) :
    IsSupercuspidal (rep J Λ) ∧ swanConductor F (rep J Λ) * e = 3*n ∧
    ∀ ω : ContinuousQuasiChar F,
      (∀ z v, rep J Λ (scalar F z) v = (ω z:ℂ) • v) ↔
        ∀ z v, Λ ⟨scalar F z,center_mem ψ ht z⟩ v = (ω z:ℂ) • v := by
  have hi : IsInduced J Λ (rep J Λ) :=
    (isInduced_iff_equiv _).mpr ⟨Representation.Equiv.refl _⟩
  obtain ⟨hr,hw,h⟩ := classification ψ hc Λ ht _ hi
  exact ⟨hr,hw,fun ω => forall_congr' fun z => h z (center_mem ψ ht z) _⟩

include hc in
theorem positive_extension (D : Stratum F) (hs : D.simple ψ) (κ : FDRep ℂ D.J) (hκ : D.Wild κ)
    (r : D.J₀ →* D.ResGroup) (hr : D.Reduction r) (hmap : D.residueMap r)
    (σ : FDRep ℂ D.ResGroup) (hσ : Cuspidal σ) (χ : D.Z →* ℂˣ)
    (agree : ∀ (z : D.Z) (u : D.J₀), z.val = u.val →
      σ.ρ (r u) = (χ z : ℂ) • (1 : Module.End ℂ σ)) :
    ∃ δ : Representation ℂ D.J σ,
      (∀ (j : D.J) (z : D.Z) (u : D.J₀), j.val = z.val*u.val →
        δ j = (χ z : ℂ) • σ.ρ (r u)) ∧
      let Λ := Representation.tprod κ.ρ δ
      TypeAt ψ D.n (ramificationIndex F D.E) Λ ∧
      IsSupercuspidal (rep D.J Λ) ∧
      swanConductor F (rep D.J Λ) * ramificationIndex F D.E = 3*D.n := by
  obtain ⟨δ,⟨h₀,h⟩,_⟩ := D.scalar_extension ψ hc hs r hr σ χ agree
  let P : Positive ψ := ⟨D,hs,κ,hκ,r,hmap,hr,σ,hσ,δ,h₀⟩
  have ht := ClassicalInput.tensor ψ hc P
  have q := compact_classification ψ hc _ ht
  exact ⟨δ,h,ht,q.1,q.2.1⟩

include hc in
theorem zero_extension (π : Fˣ) (hπ : ord F (π:F) = 1) (c : ℂˣ)
    (σ : FDRep ℂ (GM F 1)) (hσ : Cuspidal σ) :
    ∃ δ : Representation ℂ (Compact.centerK F) σ,
      (∀ k, δ (Compact.incl F k) = σ.ρ (LocalUnram.reduce F 1 k)) ∧
      (∃ x : Compact.centerK F, x.val = scalar F π ∧ δ x = (c:ℂ) • (1 : Module.End ℂ σ)) ∧
      TypeAt ψ 0 1 δ ∧ IsSupercuspidal (rep _ δ) ∧ swanConductor F (rep _ δ) = 0 := by
  let δ := Compact.pull (Compact.project F π hπ 1) (Compact.extend F π hπ c) σ.ρ
  have he (k : K F) : δ (Compact.incl F k) = σ.ρ (LocalUnram.reduce F 1 k) := by
    change (Compact.extend F π hπ c (Compact.incl F k) : ℂ) •
      σ.ρ (Compact.project F π hπ 1 (Compact.incl F k)) = _
    rw [Compact.extend_incl,Compact.project_incl,Units.val_one,one_smul]
  have ht : TypeAt ψ 0 1 δ := ClassicalInput.depthZero ψ hc ⟨σ,hσ,δ,he⟩
  obtain ⟨hs,hw,_⟩ := compact_classification ψ hc δ ht
  refine ⟨δ,he,?_,ht,hs,by simpa using hw⟩
  obtain ⟨x,hx,hp,hc'⟩ := Compact.uniformizer F π hπ 1 c
  refine ⟨x,hx,?_⟩
  change (Compact.extend F π hπ c x : ℂ) • σ.ρ (Compact.project F π hπ 1 x) = _
  rw [hc',hp,map_one]

end
end GL3LLC.LocalTypes
