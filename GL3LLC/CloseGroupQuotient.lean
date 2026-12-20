import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Group quotients matched by a multiplicative relation

A group relation supplies corresponding representatives on both sides.
When membership in two kernels agrees on corresponding elements, the
images are independent of the chosen representatives, and the resulting
map of images is a group isomorphism.
-/

namespace GL3LLC.CloseFields

/-- A relation closed under group operations and surjective on both coordinates. -/
structure GroupRelation (G H : Type) [Group G] [Group H] where
  rel : G → H → Prop
  mul : ∀ {g g' h h'}, rel g h → rel g' h' → rel (g*g') (h*h')
  inv : ∀ {g h}, rel g h → rel g⁻¹ h⁻¹
  total : ∀ g, ∃ h, rel g h
  onto : ∀ h, ∃ g, rel g h

namespace GroupRelation

noncomputable section

variable {G H G' H' : Type} [Group G] [Group H] [Group G'] [Group H']
  (R : GroupRelation G H)

theorem one : R.rel 1 1 := by
  obtain ⟨h,hh⟩ := R.total 1
  simpa using R.mul hh (R.inv hh)

/-- Reverse the comparison. -/
def symm : GroupRelation H G where
  rel h g := R.rel g h
  mul h h' := R.mul h h'
  inv h := R.inv h
  total := R.onto
  onto := R.total

@[simp] theorem symm_rel {g : G} {h : H} : R.symm.rel h g ↔ R.rel g h := Iff.rfl

@[simp] theorem symm_symm : R.symm.symm = R := rfl

section Images

variable (f : G →* G') (f' : H →* H') (hf : Function.Surjective f)
  (hf' : Function.Surjective f') (he : ∀ {g h}, R.rel g h → (f g = 1 ↔ f' h = 1))

include he in
theorem map_eq_iff {g g' : G} {h h' : H} (hg : R.rel g h) (hg' : R.rel g' h') :
    f g = f g' ↔ f' h = f' h' := by
  simpa only [map_mul, map_inv, inv_mul_eq_one] using he (R.mul (R.inv hg) hg')

include hf in
private theorem exists_image (x : G') : ∃ g h, R.rel g h ∧ f g = x := by
  obtain ⟨g,rfl⟩ := hf x
  obtain ⟨h,hg⟩ := R.total g
  exact ⟨g,h,hg,rfl⟩

private def image (x : G') : H' :=
  f' (R.exists_image f hf x).choose_spec.choose

include he in
private theorem image_apply {g : G} {h : H} (hrel : R.rel g h) :
    R.image f f' hf (f g) = f' h := by
  have hp := (R.exists_image f hf (f g)).choose_spec.choose_spec
  exact (R.map_eq_iff f f' he hp.1 hrel).mp hp.2

/-- Descent along any two surjections whose kernels correspond. -/
def mapEquiv : G' ≃* H' where
  toFun := R.image f f' hf
  invFun := R.symm.image f' f hf'
  left_inv x := by
    obtain ⟨g,rfl⟩ := hf x
    obtain ⟨h,hg⟩ := R.total g
    rw [R.image_apply f f' hf he hg]
    exact R.symm.image_apply f' f hf' (fun h => (he h).symm) hg
  right_inv y := by
    obtain ⟨h,rfl⟩ := hf' y
    obtain ⟨g,hg⟩ := R.onto h
    rw [R.symm.image_apply f' f hf' (fun h => (he h).symm) hg]
    exact R.image_apply f f' hf he hg
  map_mul' x y := by
    obtain ⟨g,rfl⟩ := hf x
    obtain ⟨g',rfl⟩ := hf y
    obtain ⟨h,hg⟩ := R.total g
    obtain ⟨h',hg'⟩ := R.total g'
    rw [← map_mul, R.image_apply f f' hf he (R.mul hg hg'), R.image_apply f f' hf he hg,
      R.image_apply f f' hf he hg', map_mul]

theorem mapEquiv_apply {g : G} {h : H} (hrel : R.rel g h) :
    R.mapEquiv f f' hf hf' he (f g) = f' h :=
  R.image_apply f f' hf he hrel

theorem mapEquiv_symm_apply {g : G} {h : H} (hrel : R.rel g h) :
    (R.mapEquiv f f' hf hf' he).symm (f' h) = f g :=
  (R.mapEquiv f f' hf hf' he).symm_apply_eq.mpr (R.mapEquiv_apply f f' hf hf' he hrel).symm

theorem mapEquiv_symm :
    (R.mapEquiv f f' hf hf' he).symm =
      R.symm.mapEquiv f' f hf' hf (fun h => (he h).symm) := rfl

theorem mapEquiv_unique (e : G' ≃* H')
    (h : ∀ {g h}, R.rel g h → e (f g) = f' h) :
    e = R.mapEquiv f f' hf hf' he := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := hf x
  obtain ⟨y,hy⟩ := R.total g
  exact (h hy).trans (R.mapEquiv_apply f f' hf hf' he hy).symm

/-- Corresponding subgroups have corresponding images under the surjections. -/
theorem mapEquiv_mem_iff (A : Subgroup G) (B : Subgroup H)
    (hAB : ∀ {g h}, R.rel g h → (g ∈ A ↔ h ∈ B)) (x : G') :
    x ∈ A.map f ↔ R.mapEquiv f f' hf hf' he x ∈ B.map f' := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨h,hrel⟩ := R.total g
    exact ⟨h,(hAB hrel).mp hg,(R.mapEquiv_apply f f' hf hf' he hrel).symm⟩
  · rintro ⟨h,hh,hhx⟩
    obtain ⟨g,hrel⟩ := R.onto h
    exact ⟨g,(hAB hrel).mpr hh,(R.mapEquiv f f' hf hf' he).injective
      ((R.mapEquiv_apply f f' hf hf' he hrel).trans hhx)⟩

end Images

section Quotients

variable (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
  (he : ∀ {g h}, R.rel g h → (g ∈ N ↔ h ∈ M))

include he in
private theorem kernels {g : G} {h : H} (hrel : R.rel g h) :
    QuotientGroup.mk' N g = 1 ↔ QuotientGroup.mk' M h = 1 :=
  (QuotientGroup.eq_one_iff g).trans ((he hrel).trans (QuotientGroup.eq_one_iff h).symm)

/-- Quotients by corresponding normal subgroups are canonically isomorphic. -/
def quotEquiv : (G ⧸ N) ≃* (H ⧸ M) :=
  R.mapEquiv (QuotientGroup.mk' N) (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective N) (QuotientGroup.mk'_surjective M) (R.kernels N M he)

theorem quotEquiv_apply {g : G} {h : H} (hrel : R.rel g h) :
    R.quotEquiv N M he (QuotientGroup.mk g) = QuotientGroup.mk h :=
  R.mapEquiv_apply _ _ (QuotientGroup.mk'_surjective N) (QuotientGroup.mk'_surjective M)
    (R.kernels N M he) hrel

theorem quotEquiv_symm_apply {g : G} {h : H} (hrel : R.rel g h) :
    (R.quotEquiv N M he).symm (QuotientGroup.mk h) = QuotientGroup.mk g :=
  (R.quotEquiv N M he).symm_apply_eq.mpr (R.quotEquiv_apply N M he hrel).symm

theorem quotEquiv_symm :
    (R.quotEquiv N M he).symm = R.symm.quotEquiv M N (fun h => (he h).symm) := rfl

end Quotients
end
end GroupRelation
end GL3LLC.CloseFields
