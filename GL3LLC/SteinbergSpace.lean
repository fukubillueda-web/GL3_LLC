import GL3LLC.SegmentData

/-!
# The classical Steinberg representation

Take the smooth functions on the left cosets of the upper triangular
subgroup. Quotient by the sum of the subspaces from the standard
parabolics that merge a single pair of adjacent diagonal blocks.
The action is right translation, so scalar matrices act trivially.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full.Steinberg

open Filter Topology

noncomputable section

variable (F : Type) [Field F] (n : ℕ)

local notation "G" => Matrix.GeneralLinearGroup (Fin n) F

/-- A subgroup of upper block triangular matrices. -/
def blockGroup (b : Fin n → ℕ) : Subgroup G where
  carrier := {g | g.val.BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun {x y} hx hy => Matrix.BlockTriangular.mul hx hy
  inv_mem' := by
    intro g hg
    haveI := g.invertible
    change (g⁻¹).val.BlockTriangular b
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The standard upper triangular subgroup. -/
def borel : Subgroup G := blockGroup F n Fin.val

/-- Merge the blocks at positions `i` and `i+1`. This includes precisely
one extra position below the diagonal. -/
def parabolic (i : Fin (n-1)) : Subgroup G :=
  blockGroup F n fun j => if i.val < j.val then j.val - 1 else j.val

theorem mem_parabolic (i : Fin (n-1)) (g : G) :
    g ∈ parabolic F n i ↔ ∀ r c : Fin n, c < r →
      ¬ (c.val = i.val ∧ r.val = i.val+1) → g.val r c = 0 := by
  unfold parabolic
  change Matrix.BlockTriangular g.val _ ↔ _
  unfold Matrix.BlockTriangular
  dsimp only
  constructor
  · intro h r c hr hc
    apply h
    split_ifs <;> omega
  · intro h r c hrc
    apply h <;> split_ifs at hrc <;> omega

theorem borel_le_parabolic (i : Fin (n-1)) : borel F n ≤ parabolic F n i := by
  intro g hg
  rw [mem_parabolic]
  exact fun r c hrc _ => hg hrc

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Smooth functions on the complete flag variety. Smoothness is
invariance under right translation by a neighborhood of the identity. -/
def flags : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ b ∈ borel F n, ∀ x, f (b * x) = f x) ∧
    ∀ᶠ u in 𝓝 (1 : G), ∀ x, f (x * u) = f x}
  zero_mem' := ⟨fun _ _ _ => rfl, Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro b hb x
      rw [Pi.add_apply, Pi.add_apply, hf b hb, hg b hb]
    · filter_upwards [hf',hg'] with u hu hv x
      rw [Pi.add_apply, Pi.add_apply, hu, hv]
  smul_mem' := by
    rintro z f ⟨hf,hf'⟩
    constructor
    · intro b hb x
      rw [Pi.smul_apply, Pi.smul_apply, hf b hb]
    · filter_upwards [hf'] with u hu x
      rw [Pi.smul_apply, Pi.smul_apply, hu]

private theorem translate_mem (g : G) (f : flags F n) :
    (fun x => f.val (x * g)) ∈ flags F n := by
  refine ⟨fun b hb x => ?_,?_⟩
  · dsimp only
    rw [mul_assoc, f.property.1 b hb]
  · have ht : Tendsto (fun u : G => g⁻¹ * u * g) (𝓝 1) (𝓝 1) := by
      have hc : Continuous (fun u : G => g⁻¹ * u * g) := by fun_prop
      simpa using hc.tendsto 1
    filter_upwards [ht.eventually f.property.2] with u hu x
    simpa only [mul_assoc, mul_inv_cancel_left] using hu (x * g)

/-- The smooth induction of the trivial Borel character without a modulus factor. -/
def translate : Representation ℂ G (flags F n) where
  toFun g :=
    { toFun := fun f => ⟨_,translate_mem F n g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_assoc x g h).symm

theorem translate_apply (g : G) (f : flags F n) (x : G) :
    (translate F n g f).val x = f.val (x * g) := rfl

/-- Pullbacks from the partial flag variety forgetting the `i`th step. -/
def partialFlags (i : Fin (n-1)) : Submodule ℂ (flags F n) where
  carrier := {f | ∀ p ∈ parabolic F n i, ∀ x, f.val (p * x) = f.val x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hf hg p hp x => congrArg₂ (· + ·) (hf p hp x) (hg p hp x)
  smul_mem' := fun z _ hf p hp x => congrArg (z • ·) (hf p hp x)

/-- The sum over the simple roots. For rank two this consists of
constants, and for rank three it is the sum of the two maximal parabolic spaces. -/
def relations : Submodule ℂ (flags F n) := ⨆ i, partialFlags F n i

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem relations_two (f : flags F 2) :
    f ∈ relations F 2 ↔ ∀ x, f.val x = f.val 1 := by
  have hr : relations F 2 = partialFlags F 2 0 := by
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup (partialFlags F 2) 0)
    have hi : i = 0 := by omega
    rw [hi]
  rw [hr]
  constructor
  · intro h x
    have hx : x ∈ parabolic F 2 0 := (mem_parabolic F 2 0 x).mpr fun r c hrc hc => by
      exfalso
      apply hc
      constructor <;> omega
    simpa only [mul_one] using h x hx 1
  · intro h p _ x
    exact (h (p * x)).trans (h x).symm

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem relations_three :
    relations F 3 = partialFlags F 3 0 ⊔ partialFlags F 3 1 := by
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (le_iSup (partialFlags F 3) 0) (le_iSup (partialFlags F 3) 1))
  rcases show i = 0 ∨ i = 1 by fin_cases i <;> decide with rfl | rfl
  · exact le_sup_left
  · exact le_sup_right

theorem relations_stable (g : G) :
    relations F n ≤ (relations F n).comap (translate F n g) := by
  refine iSup_le fun i => le_trans ?_ (Submodule.comap_mono (le_iSup (partialFlags F n) i))
  intro f hf p hp x
  rw [translate_apply, translate_apply, mul_assoc, hf p hp]

/-- The classical Steinberg quotient. -/
abbrev space := (flags F n) ⧸ (relations F n)

def rep : Representation ℂ G (space F n) :=
  (translate F n).quotient (relations F n) (relations_stable F n)

theorem rep_mk (g : G) (f : flags F n) :
    rep F n g (Submodule.Quotient.mk f) = Submodule.Quotient.mk (translate F n g f) := rfl

/-- Every vector in the quotient has an open stabilizer. -/
theorem smooth (v : space F n) : ∀ᶠ g in 𝓝 (1 : G), rep F n g v = v := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective (relations F n) v
  filter_upwards [f.property.2] with g hg
  rw [rep_mk]
  exact congrArg Submodule.Quotient.mk (show translate F n g f = f from Subtype.ext (funext hg))

theorem scalar (t : Fˣ) (v : space F n) :
    rep F n (Units.map (algebraMap F (Matrix (Fin n) (Fin n) F)).toMonoidHom t) v = v := by
  let z : G := Units.map (algebraMap F (Matrix (Fin n) (Fin n) F)).toMonoidHom t
  have hz : z ∈ borel F n := Matrix.blockTriangular_algebraMap (t : F)
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective (relations F n) v
  have he : translate F n z f = f := by
    apply Subtype.ext
    funext x
    have hc : x * z = z * x := Units.ext (Algebra.commutes (t : F) x.val).symm
    rw [translate_apply, hc, f.property.1 z hz]
  rw [rep_mk, he]

theorem smooth_two (v : space F 2) :
    IsOpen (RankTwo.stabilizer (rep F 2) v : Set (RankTwo.Group2 F)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (smooth F 2 v)

open Section17IwahoriPowers Section17IwahoriFixedVector Section17DeterminantDepth

private theorem tendsto_of_depth (x : ℕ → F) (h : ∀ d, x d ∈ lattice F (d+1 : ℕ)) :
    Tendsto x atTop (𝓝 0) := by
  refine (IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mpr ?_
  intro r hr
  obtain ⟨u,rfl⟩ := ValuativeRel.valuation_surjective r
  have hu : u ≠ 0 := fun h => hr (h ▸ map_zero _)
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp ((ord_ne_top_iff F).mpr hu)
  filter_upwards [eventually_ge_atTop d.toNat] with b hb
  rw [← not_le, ← Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F),
    ← ord_le_ord_iff, not_le, ← hd]
  refine lt_of_lt_of_le ?_ ((mem_lattice F).mp (h b))
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- Principal congruence subgroups are cofinal among identity neighborhoods. -/
theorem exists_entry_depth (s : Set (Matrix.GeneralLinearGroup (Fin 3) F))
    (hs : s ∈ 𝓝 1) :
    ∃ a : ℕ, ∃ ha : 0 < a, ∀ (X : Matrix (Fin 3) (Fin 3) F)
      (hX : HasEntryDepth F a X), oneAddGL F ha X hX ∈ s := by
  by_contra! h
  choose X hx hbad using fun d : ℕ => h (d+1) (Nat.succ_pos d)
  let L := {Y : Matrix (Fin 3) (Fin 3) F // InIwahoriPower F 1 Y}
  let Z : L := ⟨0,fun _ _ => zero_mem _⟩
  let Y (d : ℕ) : L :=
    ⟨X d,fun i j => lattice_antitone F (by unfold entryDepth; omega) (hx d i j)⟩
  have hy : Tendsto Y atTop (𝓝 Z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_of_depth F (fun d => X d i j) (fun d => hx d i j)
  have hz : IwahoriUnits.oneAdd F 1 (by decide) Z.val Z.property = 1 := by
    apply Units.ext
    rw [IwahoriUnits.oneAdd_val]
    exact add_zero _
  have ht := ((IwahoriTopology.continuous_oneAdd F 1 (by decide)).tendsto Z).comp hy
  obtain ⟨d, hd⟩ := (ht.eventually (show ∀ᶠ g in 𝓝 (IwahoriUnits.oneAdd F 1
    (by decide) Z.val Z.property), g ∈ s by rw [hz]; exact hs)).exists
  apply hbad d
  convert hd using 1
  apply Units.ext
  rfl

theorem smooth_three : Section17Supercuspidal.IsSmooth (rep F 3) := by
  intro v
  exact exists_entry_depth F {g | rep F 3 g v = v} (smooth F 3 v)

end
end GL3LLC.Full.Steinberg
