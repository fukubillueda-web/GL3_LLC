import GL3LLC.ClassicalVectorInduction
import GL3LLC.IwahoriRegularTrace
import GL3LLC.IwahoriOrderNormalizer
import GL3LLC.IwahoriRegularEntries
import GL3LLC.RegularClasses

/-!
# Compact induction of regular classes

If a linear map intertwines two inflated actions, it is nonzero on a
translate of a regular eigenvector. Testing the conjugated next layer
on this vector forces the translating element into the normalizer.
The same argument handles both irreducibility and uniqueness.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.IwahoriNormalizer

open GodementJacquet IwahoriUnits IwahoriTopology Section17Supercuspidal
  VectorInduction CompactLineCriterion FiniteIrreducible CubicResidueData

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : Fˣ) (hπ : ord F (π : F) = 1)
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m) (θ : FiniteAddChar (ResidueField F)) (ht : θ ≠ 1)
  (A B : Irrep (Kbar π m))

def inflate : Representation ℂ (K F) A.space := MonoidHom.comp A.rep (project π m)

theorem inflate_irr : (inflate π m A).IsIrreducible :=
  (irreducible_quotient A.rep _ (project_surjective π m)).mpr A.irr

theorem inflate_trivial (k : K F) (hk : k ∈ denominator π m) (v : A.space) :
    inflate π m A k v = v := by
  have he : project π m k = 1 := by
    rw [← MonoidHom.mem_ker,project,QuotientGroup.ker_mk']
    exact hk
  change A.rep (project π m k) v = v
  rw [he,map_one,Module.End.one_apply]

theorem inflate_deep (k : K F) (hk : k.val ∈ U F ((m:ℤ)+1) (by positivity)) (v : A.space) :
    inflate π m A k v = v :=
  inflate_trivial π m A k (le_sup_right (a := Subgroup.zpowers (scalarK F π))
    (b := (U F ((m:ℤ)+1) (by positivity)).subgroupOf (K F)) hk) v

theorem regular_vector_iff :
    Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls ↔
    ∃ (a : Coeff F) (v : A.space), v ≠ 0 ∧
      ∀ x : U F (m:ℤ) (by exact_mod_cast hm),
      inflate π m A ⟨x.val,U_le_K F _ _ x.property⟩ v =
        (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) θ a x : ℂ) • v := by
  rw [regular_cls_iff]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,v,hv,he⟩
    refine ⟨a,v,hv,?_⟩
    intro x
    rw [← barChar_apply]
    exact he (projectU π m hm x)
  · rintro ⟨a,v,hv,he⟩
    refine ⟨_,⟨a,rfl⟩,v,hv,?_⟩
    intro k
    obtain ⟨x,rfl⟩ := projectU_surjective π m hm k
    rw [barChar_apply]
    exact he x

set_option maxHeartbeats 600000 in
include hp ht in
theorem intertwining_regular (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls)
    (g : Group3 F) (hi : IntertwinesAt (K F) (inflate π m A) (inflate π m B) g) : g ∈ K F := by
  obtain ⟨a,v,hv,he⟩ := (regular_vector_iff π hπ m hm θ A).mp ha
  obtain ⟨T,hT,hinter⟩ := hi
  obtain ⟨k,hk⟩ := exists_translate _ (inflate_irr π m A) T hT v hv
  apply ((K F).mul_mem_cancel_right k.property).mp
  have hp' : ¬ (3:ℤ) ∣ (m:ℤ) := by exact_mod_cast hp
  apply regular_mem_K π hπ (m:ℤ) (by exact_mod_cast hm) hp' θ ht a
  intro x hx
  let u : K F := ⟨x.val,U_le_K F _ _ x.property⟩
  let j := k * u * k⁻¹
  have hj : g*j.val*g⁻¹ ∈ U F ((m:ℤ)+1) (by positivity) := by
    simpa only [j,u,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_rev] using hx
  have h := hinter j (U_le_K F _ _ hj) (inflate π m A k v)
  rw [inflate_deep π m hm B _ hj,← Module.End.mul_apply,← map_mul,
    show j * k = k * u by simp [j],map_mul,Module.End.mul_apply] at h
  have hu : inflate π m A u v =
      (gradedChar π hπ (m:ℤ) (by exact_mod_cast hm) θ a x : ℂ) • v := he x
  rw [hu,map_smul,map_smul] at h
  apply Units.ext
  exact smul_left_injective ℂ hk (h.trans (one_smul ℂ _).symm)

theorem intertwining_self (g : Group3 F) (hg : g ∈ K F) :
    IntertwinesAt (K F) (inflate π m A) (inflate π m A) g := by
  letI := PlaneEigenvector.nontrivial_of_irreducible _ A.irr
  let k : K F := ⟨g,hg⟩
  let Λ := inflate π m A
  refine ⟨Λ k,?_,?_⟩
  · intro h
    have he := map_mul Λ k⁻¹ k
    rw [inv_mul_cancel,map_one,h,mul_zero] at he
    exact one_ne_zero he
  · intro x _ v
    change Λ k (Λ x v) = Λ (k*x*k⁻¹) (Λ k v)
    rw [← Module.End.mul_apply,← map_mul,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]

include hp ht in
theorem regular_supercuspidal (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls) :
    IsSupercuspidal (rep (K F) (inflate π m A)) := by
  refine ClassicalIntertwining.vector_compact_induction F _ _ (inflate_irr π m A) (isOpen_K F)
    ⟨U F ((m:ℤ)+1) (by omega), isOpen_U F _ _, U_le_K F _ _, inflate_deep π m hm A⟩
    (compact_mod_center_K F) ?_
  exact fun g => ⟨intertwining_regular π hπ m hm hp θ ht A A ha g,intertwining_self π m A g⟩

include hp ht in
theorem induction_injective (ha : Regular (Hbar π m hm) (regularChars π hπ m hm θ) A.cls)
    (e : Representation.Equiv (rep (K F) (inflate π m A)) (rep (K F) (inflate π m B))) :
    A.cls = B.cls := by
  letI := PlaneEigenvector.nontrivial_of_irreducible _ A.irr
  letI := inflate_irr π m A
  letI := inflate_irr π m B
  obtain ⟨g,hg⟩ := intertwines_of_equiv _ _ _ e
  obtain ⟨i⟩ := equiv_of_intertwines _ _ _ g
    (intertwining_regular π hπ m hm hp θ ht A B ha g hg) hg
  apply (Irrep.cls_eq_iff A B).mpr
  refine ⟨Representation.Equiv.mk i.toLinearEquiv ?_⟩
  intro x
  obtain ⟨k,rfl⟩ := project_surjective π m x
  exact LinearMap.ext (i.toIntertwiningMap.isIntertwining _ _ k)

theorem induction_congr (h : A.cls = B.cls) :
    Nonempty (Representation.Equiv (rep (K F) (inflate π m A)) (rep (K F) (inflate π m B))) := by
  obtain ⟨i⟩ := (Irrep.cls_eq_iff A B).mp h
  exact ⟨transferEquiv (Representation.Equiv.mk i.toLinearEquiv
    (fun k => LinearMap.ext (i.toIntertwiningMap.isIntertwining _ _ (project π m k))))⟩

theorem induction_scalar (v : space (K F) (inflate π m A)) :
    rep (K F) (inflate π m A) (scalars F π) v = v := by
  apply Subtype.ext; funext g
  rw [rep_apply,show g * scalars F π = (scalarK F π).val * g from
    Units.ext (Algebra.commutes (π:F) g.val).symm,v.property.1]
  apply inflate_trivial
  exact (show Subgroup.zpowers (scalarK F π) ≤ denominator π m from le_sup_left)
    (Subgroup.mem_zpowers _)

theorem induction_swan (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (ha : Regular (Hbar π m hm) (regularChars π hπ m hm (basePsi F ψ hψ)) A.cls)
    (hρ : IsSupercuspidal (rep (K F) (inflate π m A))) :
    Section17ClassicalDepth.swanConductor F (rep (K F) (inflate π m A)) = m := by
  obtain ⟨a,v,hv,he⟩ := (regular_vector_iff π hπ m hm _ A).mp ha
  refine swan_of_regular π hπ ψ hψ _ hρ m hm a (includeOne (K F) (inflate π m A) v)
    ((map_ne_zero_iff _ (includeOne_injective _ _)).mpr hv) ?_
  intro x
  rw [← map_smul,← he]
  exact (includeOne_comm (K F) (inflate π m A) ⟨x.val,U_le_K F _ _ x.property⟩ v).symm

end
end GL3LLC.IwahoriNormalizer
