import GL3LLC.RankThreeMatching
import GL3LLC.WeilNormalizingTwist

/-!
# Matching at prime-to-three Swan conductor

Matching preserves the uniformizer normalization. The local converse
theorem and the equality of finite counts give uniqueness in the normalized
families. A common unramified determinant twist removes the normalization.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Swan conductor `m` and trivial action of the scalar uniformizer. -/
def NormalizedAuto (π : Fˣ) (m : ℕ) :=
  {a : AutoClass F // a.swan = m ∧ ∀ A : Auto F, A.cls = a → ∀ v : A.space,
    A.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom π) v = v}

/-- Swan conductor `m` and determinant one at the uniformizer. -/
def NormalizedWeil (π : Fˣ) (m : ℕ) :=
  {r : WeilClass F // r.swan = m ∧ r.det π = 1}

/-- The determinant of a match detects trivial action of a scalar on
every representative of the automorphic class. -/
theorem Match.det_eq_one_iff {ψ : LocalAddCharData F} {a : AutoClass F} {r : WeilClass F}
    (h : Match ψ a r) (π : Fˣ) :
    r.det π = 1 ↔ ∀ A : Auto F, A.cls = a → ∀ v : A.space,
      A.rep (Units.map (algebraMap F (GodementJacquet.Mat F)).toMonoidHom π) v = v := by
  constructor
  · rintro hπ A rfl v
    rw [(A.scalar_cls r.det).mp h.1 π v, hπ, Units.val_one, one_smul]
  · intro hπ
    obtain ⟨A,rfl⟩ := Auto.cls_surjective a
    letI := PlaneEigenvector.nontrivial_of_irreducible A.rep A.superc.irreducible
    obtain ⟨v,hv⟩ := exists_ne (0 : A.space)
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (r.det π : ℂ) • v = (↑(1 : ℂˣ) : ℂ) • v
    rw [← (A.scalar_cls r.det).mp h.1 π v, hπ A rfl, Units.val_one, one_smul]

/-- Every class has a determinant-normalized unramified twist of the same Swan conductor. -/
theorem WeilClass.normalize (r : WeilClass F) (ψ : LocalAddCharData F)
    (hψ : ψ.conductor = -1) (π : Fˣ) (hπ : ord F (π : F) = 1) :
    ∃ ν : ContinuousQuasiChar F, (∀ u ∈ unitGroup F, ν u = 1) ∧
      (r.twist ν).swan = r.swan ∧ (r.twist ν).det π = 1 := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  obtain ⟨ν,hu,hs,hd⟩ := normalizing_twist F R.rep R.sm R.irr R.dim ψ hψ π hπ
  refine ⟨ν,hu,?_,?_⟩
  · rw [← Weil.cls_twist, Weil.swan_cls _ ψ, Weil.swan_cls _ ψ]
    exact hs
  · obtain ⟨g,hg⟩ := (reciprocity F).1 π
    rw [← Weil.cls_twist, Weil.det_cls, ← hg, ← lift_apply, ← Weil.det_spec]
    exact hd g hg

/-- A choice of a match on each normalized automorphic class is injective
by local converse. Equal cardinalities force this choice to exhaust the
normalized Weil classes and thus to contain every matching pair. -/
theorem normalized_correspondence (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (m : ℕ) (exist : ∀ a : AutoClass F, a.swan = m → ∃ r, Match ψ a r)
    (hc : Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m))
    (hf : Finite (NormalizedWeil π m)) :
    ∃ e : NormalizedAuto π m ≃ NormalizedWeil π m,
      ∀ a r, Match ψ a.val r.val ↔ e a = r := by
  have hex (a : NormalizedAuto π m) : ∃ r : NormalizedWeil π m, Match ψ a.val r.val := by
    obtain ⟨r,h⟩ := exist a.val a.property.1
    exact ⟨⟨r,(h.swan hψ).trans a.property.1,(h.det_eq_one_iff π).mpr a.property.2⟩,h⟩
  choose f h using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := h a
    rw [hab] at ha
    exact Subtype.ext (ha.unique_auto (h b) hψ)
  have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩
  refine ⟨Equiv.ofBijective f hbij, fun a r => ?_⟩
  change Match ψ a.val r.val ↔ f a = r
  constructor
  · obtain ⟨b,rfl⟩ := hbij.surjective r
    intro ha
    exact congrArg f (Subtype.ext (ha.unique_auto (h b) hψ))
  · rintro rfl
    exact h a

/-- The prime-to-three correspondence, obtained by undoing a common
normalizing twist. Coprimality with three enters through existence and the counts. -/
theorem prime_correspondence (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (π : Fˣ) (hπ : ord F (π : F) = 1) (m : ℕ) (_hp : ¬ 3 ∣ m)
    (exist : ∀ a : AutoClass F, a.swan = m → ∃ r, Match ψ a r)
    (hc : Nat.card (NormalizedAuto π m) = Nat.card (NormalizedWeil π m))
    (hf : Finite (NormalizedWeil π m)) :
    (∀ a : AutoClass F, a.swan = m → ∃! r, Match ψ a r) ∧
      (∀ r : WeilClass F, r.swan = m → ∃! a, Match ψ a r) := by
  obtain ⟨e,he⟩ := normalized_correspondence ψ hψ π m exist hc hf
  constructor
  · intro a ha
    obtain ⟨r,h⟩ := exist a ha
    refine ⟨r,h,?_⟩
    intro s k
    obtain ⟨ν,_,hs,hd⟩ := r.normalize ψ hψ π hπ
    have hr := hs.trans ((h.swan hψ).trans ha)
    have ha' := ((h.twist ν).swan hψ).symm.trans hr
    have hu := ((h.twist ν).det_eq_one_iff π).mp hd
    let a' : NormalizedAuto π m := ⟨a.twist ν,ha',hu⟩
    let r' : NormalizedWeil π m := ⟨r.twist ν,hr,hd⟩
    let s' : NormalizedWeil π m := ⟨s.twist ν,((k.twist ν).swan hψ).trans ha',
      ((k.twist ν).det_eq_one_iff π).mpr hu⟩
    have heq : s' = r' := ((he a' s').mp (k.twist ν)).symm.trans ((he a' r').mp (h.twist ν))
    exact WeilClass.twist_inj ν (congrArg Subtype.val heq)
  · intro r hr
    obtain ⟨ν,_,hs,hd⟩ := r.normalize ψ hψ π hπ
    let r' : NormalizedWeil π m := ⟨r.twist ν,hs.trans hr,hd⟩
    have h := (he (e.symm r') r').mpr (e.apply_symm_apply r')
    have k : Match ψ ((e.symm r').val.twist ν⁻¹) r := by
      change Match ψ _ (r.twist ν) at h
      simpa only [WeilClass.twist_cancel] using h.twist ν⁻¹
    exact ⟨_,k,fun _ h' => h'.unique_auto k hψ⟩

end GL3LLC.RankThree
