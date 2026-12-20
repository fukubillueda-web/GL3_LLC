import GL3LLC.CompactInductionTransitivity
import GL3LLC.FiniteIrreducible
import GL3LLC.PlaneDimension

/-!
# Intertwiners of compact inductions

A function supported on the inducing subgroup realizes each inducing
vector. Translating this function realizes the subgroup action.
Evaluating its image under an isomorphism of compact inductions gives
a nonzero intertwiner on a conjugate intersection.
-/

namespace GL3LLC.VectorInduction

open scoped Classical
noncomputable section

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (J : Subgroup G) (Λ : Representation ℂ J V) (Λ' : Representation ℂ J W)

def single (v : V) : space J Λ := by
  let f : G → V := fun x => if hx : x ∈ J then Λ ⟨x,hx⟩ v else 0
  refine ⟨f,?_,{1},?_⟩
  · intro j x
    by_cases hx : x ∈ J
    · have h : j.val * x ∈ J := J.mul_mem j.property hx
      simp only [f,dif_pos hx,dif_pos h]
      exact LinearMap.congr_fun (map_mul Λ j (⟨x,hx⟩ : J)) v
    · have h : j.val * x ∉ J := fun k => hx ((J.mul_mem_cancel_left j.property).mp k)
      simp only [f,dif_neg hx,dif_neg h,map_zero]
  · intro x hx
    have h : x ∈ J := by by_contra hn; exact hx (dif_neg hn)
    exact ⟨⟨x,h⟩,1,Finset.mem_singleton_self _,(mul_one x).symm⟩

def includeOne : V →ₗ[ℂ] space J Λ where
  toFun := single J Λ
  map_add' v w := by
    apply Subtype.ext; funext x
    by_cases h : x ∈ J <;> simp [single,h]
  map_smul' c v := by
    apply Subtype.ext; funext x
    by_cases h : x ∈ J <;> simp [single,h]

@[simp] theorem includeOne_apply (v : V) (j : J) :
    (includeOne J Λ v).val j.val = Λ j v := dif_pos j.property

@[simp] theorem includeOne_one (v : V) : (includeOne J Λ v).val 1 = v := by
  simpa only [Subgroup.coe_one,map_one,Module.End.one_apply] using includeOne_apply J Λ v 1

theorem includeOne_injective : Function.Injective (includeOne J Λ) := by
  intro v w h
  simpa only [includeOne_one] using congrArg (fun f : space J Λ => f.val 1) h

theorem includeOne_comm (j : J) (v : V) :
    includeOne J Λ (Λ j v) = rep J Λ j.val (includeOne J Λ v) := by
  apply Subtype.ext; funext x
  by_cases h : x ∈ J
  · let k : J := ⟨x,h⟩
    change (includeOne J Λ (Λ j v)).val k.val = (includeOne J Λ v).val (k*j).val
    rw [includeOne_apply,includeOne_apply,map_mul,Module.End.mul_apply]
  · have hn : x * j.val ∉ J := fun k => h ((J.mul_mem_cancel_right j.property).mp k)
    change (single J Λ (Λ j v)).val x = (single J Λ v).val (x * j.val)
    simp [single,h,hn]

/-- An intertwiner with the second action conjugated by g. -/
def IntertwinesAt (g : G) : Prop :=
  ∃ T : V →ₗ[ℂ] W, T ≠ 0 ∧ ∀ (x : J) (hx : g*x.val*g⁻¹ ∈ J) (v : V),
    T (Λ x v) = Λ' ⟨g*x.val*g⁻¹,hx⟩ (T v)

theorem intertwines_of_equiv [Nontrivial V] (e : Representation.Equiv (rep J Λ) (rep J Λ')) :
    ∃ g, IntertwinesAt J Λ Λ' g := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have he : e.toLinearEquiv (includeOne J Λ v) ≠ 0 :=
    (map_ne_zero_iff _ e.toLinearEquiv.injective).mpr
      ((map_ne_zero_iff _ (includeOne_injective J Λ)).mpr hv)
  obtain ⟨g,hg⟩ : ∃ g, (e.toLinearEquiv (includeOne J Λ v)).val g ≠ 0 := by
    by_contra! h
    exact he (Subtype.ext (funext h))
  let T : V →ₗ[ℂ] W :=
    (LinearMap.proj g).comp ((space J Λ').subtype.comp
      (e.toLinearEquiv.toLinearMap.comp (includeOne J Λ)))
  refine ⟨g,T,fun h => hg (LinearMap.congr_fun h v),?_⟩
  intro x hx w
  change (e.toLinearEquiv (includeOne J Λ (Λ x w))).val g = _
  rw [includeOne_comm]
  have h : e.toLinearEquiv (rep J Λ x.val (includeOne J Λ w)) =
      rep J Λ' x.val (e.toLinearEquiv (includeOne J Λ w)) :=
    e.toIntertwiningMap.isIntertwining _ _ _ _
  rw [h,rep_apply]
  simpa only [inv_mul_cancel_right,mul_assoc,inv_mul_cancel, mul_one] using!
    (e.toLinearEquiv (includeOne J Λ w)).property.1 ⟨_,hx⟩ g

theorem equiv_of_intertwines [Λ.IsIrreducible] [Λ'.IsIrreducible]
    (g : G) (hg : g ∈ J) (h : IntertwinesAt J Λ Λ' g) :
    Nonempty (Representation.Equiv Λ Λ') := by
  obtain ⟨T,hT,ht⟩ := h
  let k : J := ⟨g,hg⟩
  let L : V →ₗ[ℂ] W := (Λ' k⁻¹).comp T
  have hl (j : J) : L.comp (Λ j) = (Λ' j).comp L := by
    apply LinearMap.ext; intro v
    change Λ' k⁻¹ (T (Λ j v)) = Λ' j (Λ' k⁻¹ (T v))
    rw [ht j (k*j*k⁻¹).property]
    change Λ' k⁻¹ (Λ' (k*j*k⁻¹) (T v)) = _
    rw [← Module.End.mul_apply,← map_mul,← mul_assoc,inv_mul_cancel_left,
      map_mul,Module.End.mul_apply]
  let i : Representation.IntertwiningMap Λ Λ' := ⟨L,hl⟩
  have hn : i ≠ 0 := by
    intro hi
    apply hT
    apply LinearMap.ext; intro v
    have hz : Λ' k⁻¹ (T v) = 0 := DFunLike.congr_fun hi v
    simpa only [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,
      map_zero,LinearMap.zero_apply] using congrArg (Λ' k) hz
  have hb : Function.Bijective L := (Representation.IsIrreducible.bijective_or_eq_zero i).resolve_right hn
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective L hb) hl⟩

section Irreducible

variable {L : Type} [Group L]

theorem irreducible_criterion (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ A : Submodule ℂ V, (∀ g, ∀ v ∈ A, ρ g v ∈ A) → A ≠ ⊥ → A = ⊤ := by
  constructor
  · intro h
    refine ⟨PlaneEigenvector.nontrivial_of_irreducible ρ h,?_⟩
    intro A hA hn
    let B : Subrepresentation ρ := ⟨A, fun g v hv => hA g v hv⟩
    have hB : B ≠ ⊥ := fun he => hn (congrArg Subrepresentation.toSubmodule he)
    exact congrArg Subrepresentation.toSubmodule ((h.eq_bot_or_eq_top B).resolve_left hB)
  · rintro ⟨hn,h⟩
    apply (isSimpleOrder_iff (Subrepresentation ρ)).mpr
    refine ⟨⟨⊤,⊥,fun he => top_ne_bot (α := Submodule ℂ V)
      (congrArg Subrepresentation.toSubmodule he)⟩,?_⟩
    intro A
    by_cases ha : A = ⊥
    · exact Or.inl ha
    · exact Or.inr (Subrepresentation.ext (h A.toSubmodule (fun g _ hx =>
        A.apply_mem_toSubmodule g hx) (fun he => ha (Subrepresentation.ext he))))

theorem irreducible_quotient (ρ : Representation ℂ L V) (q : G →* L)
    (hq : Function.Surjective q) :
    Representation.IsIrreducible (MonoidHom.comp ρ q) ↔ ρ.IsIrreducible := by
  rw [irreducible_criterion,irreducible_criterion]
  apply and_congr_right
  intro _
  constructor
  · exact fun h A ha => h A (fun g => ha (q g))
  · intro h A ha
    apply h A
    intro g
    obtain ⟨k,rfl⟩ := hq g
    exact ha k

theorem exists_translate (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (T : V →ₗ[ℂ] W) (ht : T ≠ 0) (v : V) (hv : v ≠ 0) :
    ∃ g, T (ρ g v) ≠ 0 := by
  by_contra! h
  let A := ⨅ g, LinearMap.ker (T.comp (ρ g))
  have ha (x : V) : x ∈ A ↔ ∀ g, T (ρ g x) = 0 := by
    simp only [A,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hs : A = ⊤ := (irreducible_criterion ρ).mp hρ |>.2 A (by
    intro g x hx
    rw [ha]
    intro k
    rw [← Module.End.mul_apply,← map_mul]
    exact (ha x).mp hx _) ((Submodule.ne_bot_iff A).mpr ⟨v,(ha v).mpr h,hv⟩)
  apply ht
  apply LinearMap.ext; intro x
  simpa using (ha x).mp (hs.symm ▸ Submodule.mem_top) 1

theorem irreducible_of_induced (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible)
    (hi : IsInduced J Λ ρ) : Λ.IsIrreducible := by
  obtain ⟨e,he⟩ := hi
  haveI := PlaneEigenvector.nontrivial_of_irreducible ρ hρ
  refine (irreducible_criterion Λ).mpr ⟨?_,?_⟩
  · by_contra hn
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    exact (not_nontrivial_iff_subsingleton.mpr
      (e.injective.subsingleton)) inferInstance
  intro A ha hn
  let B : Submodule ℂ W :=
    { carrier := { w | ∀ g, (e w).val g ∈ A }
      add_mem' := by
        intro x y hx hy g
        rw [map_add]
        exact A.add_mem (hx g) (hy g)
      zero_mem' := by intro g; rw [map_zero]; exact A.zero_mem
      smul_mem' := by intro c x hx g; rw [map_smul]; exact A.smul_mem c (hx g) }
  have hB : B = ⊤ := by
    apply ((irreducible_criterion ρ).mp hρ).2
    · intro g x hx k
      rw [he]
      exact hx (k*g)
    obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff A).mp hn
    apply (Submodule.ne_bot_iff B).mpr
    refine ⟨e.symm (includeOne J Λ v),?_,?_⟩
    · intro g
      rw [e.apply_symm_apply]
      by_cases hg : g ∈ J
      · exact (show (includeOne J Λ v).val (⟨g,hg⟩ : J).val ∈ A by
          rw [includeOne_apply]; exact ha _ _ hv)
      · change (single J Λ v).val g ∈ A
        simp [single,hg]
    · exact (map_ne_zero_iff _ e.symm.injective).mpr
        ((map_ne_zero_iff _ (includeOne_injective J Λ)).mpr hne)
  apply Submodule.eq_top_iff'.mpr
  intro v
  have h : e.symm (includeOne J Λ v) ∈ B := by rw [hB]; exact Submodule.mem_top
  simpa only [e.apply_symm_apply,includeOne_one] using h 1

end Irreducible

section Transport

variable {J Λ Λ'}

def transfer (e : Representation.Equiv Λ Λ') : space J Λ →ₗ[ℂ] space J Λ' where
  toFun f := by
    refine ⟨fun x => e.toLinearEquiv (f.val x),?_,?_⟩
    · intro j x
      simp only [f.property.1]
      exact e.toIntertwiningMap.isIntertwining _ _ _ _
    · obtain ⟨s,hs⟩ := f.property.2
      exact ⟨s,fun g hg => hs g ((map_ne_zero_iff _ e.toLinearEquiv.injective).mp hg)⟩
  map_add' x y := Subtype.ext (funext fun g => e.toLinearEquiv.map_add (x.val g) (y.val g))
  map_smul' c x := Subtype.ext (funext fun g => e.toLinearEquiv.map_smul c (x.val g))

def transferEquiv (e : Representation.Equiv Λ Λ') :
    Representation.Equiv (rep J Λ) (rep J Λ') := by
  let t : space J Λ ≃ₗ[ℂ] space J Λ' :=
    { transfer e with
      invFun := transfer e.symm
      left_inv := fun f => Subtype.ext (funext fun g => e.toLinearEquiv.symm_apply_apply (f.val g))
      right_inv := fun f => Subtype.ext (funext fun g => e.toLinearEquiv.apply_symm_apply (f.val g)) }
  exact Representation.Equiv.mk t (fun g => LinearMap.ext fun f => rfl)

theorem isInduced_iff_equiv (ρ : Representation ℂ G W) :
    IsInduced J Λ ρ ↔ Nonempty (Representation.Equiv ρ (rep J Λ)) := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨Representation.Equiv.mk e (fun g => LinearMap.ext (h g))⟩
  · rintro ⟨e⟩
    exact ⟨e.toLinearEquiv,e.toIntertwiningMap.isIntertwining _ _⟩

end Transport

end
end GL3LLC.VectorInduction
