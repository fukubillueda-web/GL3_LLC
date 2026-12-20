import GL3LLC.LocalSkewTorus

/-!
# The congruence subgroups in splitting coordinates

All groups here are actual subgroups of GL₃ over the truncated base.
The torus times the principal congruence subgroup is the inverse image
of the reduced torus. Conjugation by the integral splitting matrix
commutes with each reduction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  (M : ℕ) (g : L ≃ₐ[F] L) (hdeg : Module.finrank F L = 3)
  (hres : residueDegree F L = 3) (he : ramificationIndex F L = 1) (hg : g ≠ 1)

local notation "O" => ringOfIntegers
local notation "ι" => algebraMap (ringOfIntegers F) (ringOfIntegers L)
local notation "σ₀" => galoisIntegerEquiv F L g
local notation "σ₁" => sigma F L M g

local notation "D₀" => integral F L g hdeg hres hg
local notation "D₁" => frame F L M g hdeg hres he hg
local notation "ι₁" => baseMap F L M he


variable (d : ℕ) (hd : d ≤ M)

def proj : R L M →+* R L d :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right hd)

theorem proj_red (x : O L) : proj L M d hd (red L M x) = red L d x := rfl

theorem proj_zero (x : R L M) : proj L M d hd x = 0 ↔ d ≤ depth L M x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  change proj L M d hd (red L M x) = 0 ↔ d ≤ depth L M (red L M x)
  rw [proj_red,← map_zero (red L d),red_eq,le_depth,and_iff_right hd]
  simp

theorem proj_comp {e : ℕ} (he' : e ≤ d) (x : R L M) :
    proj L d e he' (proj L M d hd x) = proj L M e (he'.trans hd) x := by
  obtain ⟨x,rfl⟩ := CloseFields.reduce_surjective L M x
  rfl

def reduction : GM F M →* GM F d := Matrix.GeneralLinearGroup.map (proj F M d hd)

theorem reduction_val (X : GM F M) :
    (reduction F M d hd X).val = (proj F M d hd).mapMatrix X.val := rfl

theorem reduction_le {e : ℕ} (he' : e ≤ d) {X Y : GM F M}
    (h : reduction F M d hd X = reduction F M d hd Y) :
    reduction F M e (he'.trans hd) X = reduction F M e (he'.trans hd) Y := by
  apply Units.ext
  ext i j
  change proj F M e (he'.trans hd) (X.val i j) = proj F M e (he'.trans hd) (Y.val i j)
  rw [← proj_comp F M d hd he',← proj_comp F M d hd he']
  exact congrArg (proj F d e he') (congrArg (fun U : GM F d => U.val i j) h)

theorem reduction_one (hm : 0 < M) (X Y : GM F M) :
    reduction F M 1 hm X = reduction F M 1 hm Y ↔
      (residue F M hm).mapMatrix X.val = (residue F M hm).mapMatrix Y.val := by
  have h (a b : R F M) : proj F M 1 hm a = proj F M 1 hm b ↔
      residue F M hm a = residue F M hm b := by
    obtain ⟨a,rfl⟩ := CloseFields.reduce_surjective F M a
    obtain ⟨b,rfl⟩ := CloseFields.reduce_surjective F M b
    change red F 1 a = red F 1 b ↔ residueMap F a = residueMap F b
    rw [red_eq, ← sub_eq_zero (a := residueMap F a),← map_sub,residueMap_eq_zero_iff]
    rfl
  constructor
  · intro heq
    exact Matrix.ext fun i j => (h _ _).mp (congrArg (fun U : GM F 1 => U.val i j) heq)
  · intro heq
    exact Units.ext (Matrix.ext fun i j => (h _ _).mpr (congrArg (fun U => U i j) heq))

theorem reduction_zero (X Y : GM F M) :
    reduction F M 0 (Nat.zero_le M) X = reduction F M 0 (Nat.zero_le M) Y := by
  apply Units.ext
  ext i j
  change proj F M 0 (Nat.zero_le M) (X.val i j) = proj F M 0 (Nat.zero_le M) (Y.val i j)
  rw [(proj_zero F M 0 (Nat.zero_le M) _).mpr (Nat.zero_le _),(proj_zero F M 0 (Nat.zero_le M) _).mpr (Nat.zero_le _)]

local notation "D₂" => frame F L d g hdeg hres he hg

theorem split_proj (X : Matrix3 (R F M)) :
    (proj L M d hd).mapMatrix ((D₁).split X) =
      (D₂).split ((proj F M d hd).mapMatrix X) := by
  let Z := X.map (lift F M)
  have hz : (red F M).mapMatrix Z = X := Matrix.ext fun i j => red_lift F M _
  rw [← hz]
  change (proj L M d hd).mapMatrix ((D₁).split ((red F M).mapMatrix Z)) =
      (D₂).split ((red F d).mapMatrix Z)
  rw [reduce_split,reduce_split]
  rfl

theorem split_iff (X Y : GM F M) :
    reduction F M d hd X = reduction F M d hd Y ↔
    (proj L M d hd).mapMatrix ((D₁).split X.val) =
      (proj L M d hd).mapMatrix ((D₁).split Y.val) := by
  rw [split_proj,split_proj,(D₂).injective.eq_iff]
  exact Units.ext_iff

def principal : Subgroup (GM F M) := (reduction F M d hd).ker

/-- The inverse image of the torus in the quotient at depth d.
At d=0 this is the whole matrix group. -/
def level (D : Frame (R F M) (R L M)) : Subgroup (GM F M) :=
  Subgroup.comap (reduction F M d hd) ((reduction F M d hd).comp D.embed).range

variable (D : Frame (R F M) (R L M))

omit [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

theorem level_iff (X : GM F M) : X ∈ level F L M d hd D ↔
    ∃ t, reduction F M d hd (D.embed t) = reduction F M d hd X := Iff.rfl

theorem embed_mem (t : (R L M)ˣ) : D.embed t ∈ level F L M d hd D :=
  (level_iff F L M d hd D _).mpr ⟨t,rfl⟩

theorem principal_mem {X : GM F M} (h : X ∈ principal F M d hd) :
    X ∈ level F L M d hd D :=
  (level_iff F L M d hd D _).mpr ⟨1,by rw [map_one,map_one]; exact (MonoidHom.mem_ker.mp h).symm⟩

theorem level_le {e : ℕ} (he' : e ≤ d) :
    level F L M d hd D ≤ level F L M e (he'.trans hd) D := by
  intro X h
  obtain ⟨t,ht⟩ := (level_iff F L M d hd D X).mp h
  exact (level_iff F L M e _ D X).mpr ⟨t,reduction_le F M d hd he' ht⟩

theorem level_product (X : GM F M) : X ∈ level F L M d hd D ↔
    ∃ t, ∃ u ∈ principal F M d hd, X = D.embed t * u := by
  rw [level_iff]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,(D.embed t)⁻¹ * X,?_,(mul_inv_cancel_left _ _).symm⟩
    rw [principal,MonoidHom.mem_ker,map_mul,map_inv,ht,inv_mul_cancel]
  · rintro ⟨t,u,hu,rfl⟩
    refine ⟨t,?_⟩
    rw [map_mul,MonoidHom.mem_ker.mp hu,mul_one]

end
end GL3LLC.LocalUnram.Skew

