import GL3LLC.Section17Supercuspidal

/-!
# Compact induction of a character and its matrix coefficient

For an open subgroup the coset space is discrete. Compact support modulo
the subgroup thus means support on finitely many cosets. The function
supported on the identity coset and evaluation at the identity give the
matrix coefficient used in `thm:general-automorphic-factors`.
-/

namespace GL3LLC.CompactInducedLine

open scoped Classical

noncomputable section

variable {G : Type} [Group G] (I : Subgroup G) (χ : I →* ℂˣ)

/-- A function supported in `I * S` for some finite set `S`. -/
def FiniteSupportMod (f : G → ℂ) : Prop :=
  ∃ S : Finset G, ∀ g, f g ≠ 0 → ∃ i : I, ∃ s ∈ S, g = i.val * s

/-- Left equivariant functions of finite support modulo the subgroup. -/
def space : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ (i : I) (g : G), f (i.val * g) = (χ i : ℂ) * f g) ∧
    FiniteSupportMod I f}
  zero_mem' := ⟨by simp, ∅, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, S, hS⟩ ⟨hk, T, hT⟩
    refine ⟨?_, S ∪ T, ?_⟩
    · intro i g
      simp only [Pi.add_apply, hf, hk, mul_add]
    · intro g hg
      by_cases h : f g = 0
      · obtain ⟨i, s, hs, he⟩ := hT g (by simpa [h] using hg)
        exact ⟨i, s, Finset.mem_union_right _ hs, he⟩
      · obtain ⟨i, s, hs, he⟩ := hS g h
        exact ⟨i, s, Finset.mem_union_left _ hs, he⟩
  smul_mem' := by
    rintro a f ⟨hf, S, hS⟩
    refine ⟨?_, S, ?_⟩
    · intro i g
      simp only [Pi.smul_apply, hf, smul_eq_mul, mul_left_comm a]
    · intro g hg
      exact hS g fun h => hg (by simp [h])

theorem mem_space (f : G → ℂ) :
    f ∈ space I χ ↔ (∀ (i : I) (g : G), f (i.val * g) = (χ i : ℂ) * f g) ∧
      FiniteSupportMod I f := Iff.rfl

private theorem translate_mem (g : G) (f : space I χ) :
    (fun x => f.val (x * g)) ∈ space I χ := by
  obtain ⟨hf, S, hS⟩ := f.property
  refine ⟨fun i x => ?_, S.image (fun s => s * g⁻¹), ?_⟩
  · simp only [mul_assoc, hf]
  · intro x hx
    obtain ⟨i, s, hs, he⟩ := hS (x * g) hx
    exact ⟨i, s * g⁻¹, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩

/-- Right translations on the compactly induced space. -/
def rep : Representation ℂ G (space I χ) where
  toFun g :=
    { toFun := fun f => ⟨_, translate_mem I χ g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' := fun g h => LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

@[simp]
theorem rep_apply (g : G) (f : space I χ) (x : G) :
    (rep I χ g f).val x = f.val (x * g) := rfl

/-- The normalized inducing function, extended by zero outside the subgroup. -/
def coeff (g : G) : ℂ := if h : g ∈ I then (χ ⟨g, h⟩ : ℂ) else 0

theorem coeff_of_mem {g : G} (hg : g ∈ I) : coeff I χ g = (χ ⟨g, hg⟩ : ℂ) :=
  dif_pos hg

theorem coeff_of_notMem {g : G} (hg : g ∉ I) : coeff I χ g = 0 :=
  dif_neg hg

@[simp]
theorem coeff_one : coeff I χ 1 = 1 := by
  rw [coeff_of_mem I χ I.one_mem]
  exact congrArg Units.val (map_one χ)

@[simp]
theorem coeff_ne_zero_iff (g : G) : coeff I χ g ≠ 0 ↔ g ∈ I := by
  by_cases hg : g ∈ I
  · rw [coeff_of_mem I χ hg]
    exact iff_of_true (Units.ne_zero _) hg
  · simp [coeff_of_notMem I χ hg, hg]

@[simp]
theorem coeff_subgroup (i : I) : coeff I χ i.val = (χ i : ℂ) :=
  coeff_of_mem I χ i.property

theorem coeff_mul_left (i : I) (g : G) :
    coeff I χ (i.val * g) = (χ i : ℂ) * coeff I χ g := by
  by_cases hg : g ∈ I
  · rw [coeff_of_mem I χ hg, coeff_of_mem I χ (I.mul_mem i.property hg)]
    exact congrArg Units.val (map_mul χ i ⟨g, hg⟩)
  · have h : i.val * g ∉ I := fun he =>
      hg (by simpa using I.mul_mem (I.inv_mem i.property) he)
    rw [coeff_of_notMem I χ h, coeff_of_notMem I χ hg, mul_zero]

theorem coeff_mul_right (g : G) (i : I) :
    coeff I χ (g * i.val) = coeff I χ g * (χ i : ℂ) := by
  by_cases hg : g ∈ I
  · rw [coeff_of_mem I χ hg, coeff_of_mem I χ (I.mul_mem hg i.property)]
    exact congrArg Units.val (map_mul χ ⟨g, hg⟩ i)
  · have h : g * i.val ∉ I := fun he =>
      hg (by simpa using I.mul_mem he (I.inv_mem i.property))
    rw [coeff_of_notMem I χ h, coeff_of_notMem I χ hg, zero_mul]

theorem coeff_mem : coeff I χ ∈ space I χ := by
  refine ⟨coeff_mul_left I χ, {1}, fun g hg => ?_⟩
  exact ⟨⟨g, (coeff_ne_zero_iff I χ g).mp hg⟩, 1, Finset.mem_singleton_self _, (mul_one g).symm⟩

/-- Evaluation at the identity is a linear functional on compact induction. -/
def ev : Module.Dual ℂ (space I χ) where
  toFun f := f.val 1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp]
theorem ev_rep (g : G) (f : space I χ) : ev I χ (rep I χ g f) = f.val g :=
  congrArg f.val (one_mul g)

theorem ev_rep_subgroup (i : I) (f : space I χ) :
    ev I χ (rep I χ i.val f) = (χ i : ℂ) * ev I χ f := by
  rw [ev_rep]
  change f.val i.val = (χ i : ℂ) * f.val 1
  simpa only [mul_one] using f.property.1 i 1

theorem rep_central (z : G) (hz : z ∈ I) (hcen : ∀ g, g * z = z * g)
    (f : space I χ) : rep I χ z f = (χ ⟨z, hz⟩ : ℂ) • f := by
  apply Subtype.ext
  funext g
  rw [rep_apply, hcen]
  exact f.property.1 ⟨z, hz⟩ g

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- A realization of the representation by compact induction of the line. -/
def IsInduced : Prop :=
  ∃ e : V ≃ₗ[ℂ] space I χ, ∀ g v, e (ρ g v) = rep I χ g (e v)

/-- Transport the inducing function and evaluation functional to any
realization. Their matrix coefficient is the character extended by zero,
and the functional transforms on the left by the same character. -/
theorem exists_coefficient (h : IsInduced I χ ρ) :
    ∃ v : V, ∃ l : Module.Dual ℂ V, (∀ g, l (ρ g v) = coeff I χ g) ∧
      ∀ i : I, ∀ w : V, l (ρ i.val w) = (χ i : ℂ) * l w := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm ⟨coeff I χ, coeff_mem I χ⟩, (ev I χ).comp e.toLinearMap, ?_, ?_⟩
  · intro g
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, ev_rep]
  · intro i w
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, ev_rep_subgroup]
    rfl

/-- A central element in the inducing subgroup acts by its character value
on the entire representation. -/
theorem central (h : IsInduced I χ ρ) (z : G) (hz : z ∈ I)
    (hcen : ∀ g, g * z = z * g) (w : V) :
    ρ z w = (χ ⟨z, hz⟩ : ℂ) • w := by
  obtain ⟨e, he⟩ := h
  apply e.injective
  rw [he, map_smul, rep_central I χ z hz hcen]

end
end GL3LLC.CompactInducedLine
