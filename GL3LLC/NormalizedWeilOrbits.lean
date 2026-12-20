import GL3LLC.SupercuspidalAll

/-!
# Normalized members of unramified Weil twist orbits

The action of unramified twists is free at Swan conductor prime to three.
Once a determinant-normalized representative has been chosen, the remaining
normalizing twists are parametrized by the three cube roots of unity.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil LocalCorrectionCharacter

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem unramified_ext (π : Fˣ) (hπ : ord F (π : F) = 1)
    {ν η : ContinuousQuasiChar F} (hν : ∀ u ∈ unitGroup F, ν u = 1)
    (hη : ∀ u ∈ unitGroup F, η u = 1) (he : ν π = η π) : ν = η := by
  let p : ringOfIntegers F := ⟨π, (mem_lattice_zero_iff F).mp (by rw [mem_lattice, hπ]; simp)⟩
  have hp := (ord_eq_one_iff_isUniformizer F (p : F)).mp hπ
  have hu : unitGroupUniformizerUnit F p hp = π := Units.ext rfl
  apply ContinuousMonoidHom.ext
  intro x
  have h := unitGroupUnitPart_decomposition F p hp x
  rw [hu] at h
  rw [← h, map_mul, map_mul, hν _ (unitGroupUnitPart F p hp x).property,
    hη _ (unitGroupUnitPart F p hp x).property, map_zpow, map_zpow, he]

namespace WeilClass

/-- The orbit relation on actual rank-three Weil classes. -/
def SameOrbit (r s : WeilClass F) : Prop :=
  ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧ r.twist ν = s

variable {r s t : WeilClass F}

@[refl] theorem SameOrbit.refl (r : WeilClass F) : r.SameOrbit r :=
  ⟨1, fun _ _ => rfl, r.twist_one⟩

@[symm] theorem SameOrbit.symm (h : r.SameOrbit s) : s.SameOrbit r := by
  obtain ⟨ν, hν, rfl⟩ := h
  exact ⟨ν⁻¹, fun u hu => by simp [hν u hu], r.twist_cancel ν⟩

@[trans] theorem SameOrbit.trans (h : r.SameOrbit s) (k : s.SameOrbit t) :
    r.SameOrbit t := by
  obtain ⟨ν, hν, rfl⟩ := h
  obtain ⟨η, hη, rfl⟩ := k
  exact ⟨ν * η, fun u hu => by simp [hν u hu, hη u hu], (r.twist_twist ν η).symm⟩

theorem SameOrbit.swan_eq (h : r.SameOrbit s) : r.swan = s.swan := by
  obtain ⟨ψ, _⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨ν, hν, rfl⟩ := h
  exact (r.swan_unramified_twist ψ ν hν).symm

/-- An unramified twist stabilizing a class at prime-to-three Swan is trivial. -/
theorem unramified_stabilizer (r : WeilClass F) (hp : ¬ 3 ∣ r.swan)
    (ν : ContinuousQuasiChar F) (hu : ∀ u ∈ unitGroup F, ν u = 1)
    (h : r.twist ν = r) : ν = 1 := by
  obtain ⟨ψ, _⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨R, rfl⟩ := Weil.cls_surjective r
  rw [R.swan_cls ψ] at hp
  rw [← R.cls_twist] at h
  apply lift_injective F
  rw [lift_one]
  exact no_unramified_self_twist F R.rep ψ R.sm R.irr
    (by rw [R.dim]; exact Nat.prime_three.coprime_iff_not_dvd.mpr hp)
    (lift F ν) (fun g hg => hu _ (recMap_mem_unitGroup_of_mem_inertia F g hg))
    ((R.cls_eq_iff (R.twist ν)).mp h.symm)

theorem unramified_twist_injective (r : WeilClass F) (hp : ¬ 3 ∣ r.swan)
    {ν η : ContinuousQuasiChar F} (hν : ∀ u ∈ unitGroup F, ν u = 1)
    (hη : ∀ u ∈ unitGroup F, η u = 1) (h : r.twist ν = r.twist η) : ν = η := by
  apply mul_inv_eq_one.mp
  apply r.unramified_stabilizer hp
  · intro u hu
    simp [hν u hu, hη u hu]
  · rw [← twist_twist, h, twist_cancel]

/-- The members of the orbit with determinant one at π. -/
def NormalizedOrbit (r : WeilClass F) (π : Fˣ) :=
  {s : WeilClass F // r.SameOrbit s ∧ s.det π = 1}

private theorem det_eval_twist (r : WeilClass F) (π : Fˣ) (ν : ContinuousQuasiChar F) :
    (r.twist ν).det π = r.det π * (ν π) ^ 3 := by
  rw [det_twist]
  simp [ContinuousMonoidHom.pow_apply]

private theorem normalizedOrbitNonempty (r : WeilClass F) (hp : ¬ 3 ∣ r.swan)
    (π : Fˣ) (hπ : ord F (π : F) = 1) : Nonempty (rootsOfUnity 3 ℂ ≃ r.NormalizedOrbit π) := by
  obtain ⟨ψ, hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨ν, hu, hs, hd⟩ := r.normalize ψ hψ π hπ
  let a := r.twist ν
  have ha : r.SameOrbit a := ⟨ν, hu, rfl⟩
  have hp' : ¬ 3 ∣ a.swan := by rwa [show a.swan = r.swan from hs]
  choose χ hχ hval using (fun z : rootsOfUnity 3 ℂ => exists_unramified_value F π hπ z.val)
  let f : rootsOfUnity 3 ℂ → r.NormalizedOrbit π := fun z =>
    ⟨a.twist (χ z), ha.trans ⟨χ z, hχ z, rfl⟩, by
      rw [det_eval_twist, show a.det π = 1 from hd, hval, one_mul]
      exact (mem_rootsOfUnity _ _).mp z.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro z w he
    have hx := a.unramified_twist_injective hp' (hχ z) (hχ w) (congrArg Subtype.val he)
    exact Subtype.ext ((hval z).symm.trans ((DFunLike.congr_fun hx π).trans (hval w)))
  · rintro ⟨s, h, hdet⟩
    obtain ⟨η, hη, rfl⟩ := ha.symm.trans h
    rw [det_eval_twist, show a.det π = 1 from hd, one_mul] at hdet
    let z : rootsOfUnity 3 ℂ := ⟨η π, (mem_rootsOfUnity _ _).mpr hdet⟩
    have he : χ z = η := unramified_ext π hπ (hχ z) hη (hval z)
    exact ⟨z, Subtype.ext (congrArg a.twist he)⟩

def normalizedOrbitEquiv (r : WeilClass F) (hp : ¬ 3 ∣ r.swan)
    (π : Fˣ) (hπ : ord F (π : F) = 1) : rootsOfUnity 3 ℂ ≃ r.NormalizedOrbit π :=
  Classical.choice (r.normalizedOrbitNonempty hp π hπ)

theorem normalizedOrbit_card (r : WeilClass F) (hp : ¬ 3 ∣ r.swan)
    (π : Fˣ) (hπ : ord F (π : F) = 1) : Nat.card (r.NormalizedOrbit π) = 3 := by
  rw [← Nat.card_congr (r.normalizedOrbitEquiv hp π hπ)]
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity

end WeilClass

def weilOrbitSetoid (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) : Setoid {r : WeilClass F // r.swan = m} where
  r a b := a.val.SameOrbit b.val
  iseqv := {
    refl := fun a => .refl a.val
    symm := fun h => h.symm
    trans := fun h k => h.trans k }

/-- Unramified twist orbits with specified Swan conductor. -/
abbrev WeilTwistOrbits (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) := Quotient (weilOrbitSetoid F m)

def NormalizedWeil.orbit {π : Fˣ} {m : ℕ} (r : NormalizedWeil π m) : WeilTwistOrbits F m :=
  Quotient.mk _ ⟨r.val, r.property.1⟩

private def normalizedFiberEquiv (π : Fˣ) (m : ℕ) (q : WeilTwistOrbits F m) :
    {s : NormalizedWeil π m // s.orbit = q} ≃ q.out.val.NormalizedOrbit π where
  toFun s := ⟨s.val.val, by
    have h : Quotient.mk (weilOrbitSetoid F m) q.out =
        Quotient.mk (weilOrbitSetoid F m) ⟨s.val.val, s.val.property.1⟩ :=
      (Quotient.out_eq q).trans s.property.symm
    exact Quotient.exact h, s.val.property.2⟩
  invFun s := ⟨⟨s.val, s.property.1.swan_eq.symm.trans q.out.property, s.property.2⟩, by
    apply Eq.trans _ (Quotient.out_eq q)
    exact Quotient.sound s.property.1.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- After choosing representatives, the normalized family is the product
of the three roots of unity with the space of unramified twist orbits. -/
def normalizedWeilEquivOrbits (π : Fˣ) (hπ : ord F (π : F) = 1)
    (m : ℕ) (hp : ¬ 3 ∣ m) :
    NormalizedWeil π m ≃ rootsOfUnity 3 ℂ × WeilTwistOrbits F m := by
  let E (q : WeilTwistOrbits F m) :
      {s : NormalizedWeil π m // s.orbit = q} ≃ rootsOfUnity 3 ℂ :=
    (normalizedFiberEquiv π m q).trans
      (q.out.val.normalizedOrbitEquiv (by rw [q.out.property]; exact hp) π hπ).symm
  exact (Equiv.sigmaFiberEquiv NormalizedWeil.orbit).symm.trans
    ((Equiv.sigmaCongrRight E).trans ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)))

theorem normalizedWeil_card_orbits (π : Fˣ) (hπ : ord F (π : F) = 1)
    (m : ℕ) (hp : ¬ 3 ∣ m) :
    Nat.card (NormalizedWeil π m) = 3 * Nat.card (WeilTwistOrbits F m) := by
  rw [Nat.card_congr (normalizedWeilEquivOrbits π hπ m hp), Nat.card_prod,
    (Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity]

end
end GL3LLC.RankThree
