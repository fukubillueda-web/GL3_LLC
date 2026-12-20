import GL3LLC.LocalSkewSpan
import GL3LLC.LocalSkewCentral
import GL3LLC.LocalSkewNorm
import GL3LLC.LocalSkewBasis

/-!
# The scalar subgroups in the inducing group

The inducing group is T K^{⌊r/2⌋}. Its principal part at a level d is
U_L¹ K^d, and its scalar part is obtained by adjoining central lifts of
the base residue units. At r=1 the inducing group is the full group.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

structure Chart (F L : Type) [Field F] [Field L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [ValuativeExtension F L] (r M : ℕ) where
  g : L ≃ₐ[F] L
  hdeg : Module.finrank F L = 3
  hres : residueDegree F L = 3
  he : ramificationIndex F L = 1
  hg : g ≠ 1
  hr : 0 < r
  hm : r < M

namespace Chart

variable {F L : Type} [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  {r M : ℕ} (C : Chart F L r M)

local notation "k" => ResidueField F
local notation "l" => ResidueField L
local notation "c₁" => algebraMap (ResidueField F) (ResidueField L)



section
omit [Module.Finite F L] [IsGalois F L]
include C in
theorem pos : 0 < M := C.hr.trans C.hm
include C in
theorem two : 1 < M := lt_of_le_of_lt C.hr C.hm
include C in
theorem half_le : r / 2 ≤ M := (Nat.div_le_self r 2).trans C.hm.le
include C in
theorem lo_le : lower r ≤ M := max_le C.pos C.half_le
include C in
theorem hi_le : upper r ≤ M := by
  have := C.hm
  unfold upper
  omega
include C in
theorem bounds : lower r ≤ upper r := by
  have := C.hr
  unfold lower upper
  omega

end

abbrev D := frame F L M C.g C.hdeg C.hres C.he C.hg
abbrev H := level F L M (r/2) C.half_le C.D

def E : (R L M)ˣ →* C.H :=
  C.D.embed.codRestrict C.H (embed_mem F L M (r/2) C.half_le C.D)

theorem E_coe (t : (R L M)ˣ) : (C.E t).val = C.D.embed t := rfl

theorem E_split (t : (R L M)ˣ) :
    C.D.split (C.E t).val.val = diag C.D.σ t := C.D.split_embed t

def z : kˣ →* (R L M)ˣ :=
  (Units.map (baseMap F L M C.he).toMonoidHom).comp
    ((Units.map (red F M).toMonoidHom).comp (teichmullerUnits F))

def Z : kˣ →* C.H := C.E.comp C.z

theorem Z_coe (c : kˣ) : (C.Z c).val = center F M (unitLift F M c) :=
  embed_central F L M C.g C.hdeg C.hres C.he C.hg _

theorem Z_comm (c : kˣ) (h : C.H) : C.Z c * h = h * C.Z c := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,C.Z_coe,center_comm]

omit [Module.Finite F L] in
theorem z_res (c : kˣ) : residue L M C.pos (C.z c) = c₁ (c:k) :=
  residue_central F L M C.he C.pos c

def part (d : ℕ) (hd : d ≤ M) : Subgroup C.H :=
  ((level F L M d hd C.D) ⊓ principal F M 1 C.pos).comap C.H.subtype

abbrev U := C.part (lower r) C.lo_le
abbrev V := C.part (upper r) C.hi_le

theorem part_iff (d : ℕ) (hd : d ≤ M) (x : C.H) :
    x ∈ C.part d hd ↔ x.val ∈ level F L M d hd C.D ∧ x.val ∈ principal F M 1 C.pos := Iff.rfl

theorem nested : C.V ≤ C.U := fun _ h =>
  ⟨level_le F L M (upper r) C.hi_le C.D C.bounds h.1,h.2⟩

theorem separated (c : kˣ) (h : C.Z c ∈ C.U) : c = 1 := by
  have he : reduction F M 1 C.pos (C.Z c).val = 1 := h.2
  rw [C.Z_coe,← map_one (reduction F M 1 C.pos),eq_comm,← scalar_iff] at he
  have ht : (1:Matrix3 k) = (c:k) • (1:Matrix3 k) := by
    simpa [ScalarAt] using he
  have h₁ := congrArg (fun m => m 0 0) ht
  exact Units.ext (by simpa using h₁.symm)

abbrev shallow := Central.product C.Z C.Z_comm C.U
abbrev deep := Central.product C.Z C.Z_comm C.V

theorem nested_center : C.deep ≤ C.shallow := Central.mono _ _ _ _ C.nested

theorem E_principal (t : (R L M)ˣ) (ht : residue L M C.pos t = 1) :
    C.E t ∈ C.V := by
  refine ⟨embed_mem F L M (upper r) C.hi_le C.D t,?_⟩
  change C.D.embed t ∈ principal F M 1 C.pos
  rw [principal,MonoidHom.mem_ker,← map_one (reduction F M 1 C.pos),reduction_one]
  have h := (embed_scalar F L M C.g C.hdeg C.hres C.he C.hg C.pos t 1).mpr
    (by simpa using ht)
  simpa [ScalarAt] using h

omit [Module.Finite F L] in
theorem center_factor (c : kˣ) (t : (R L M)ˣ) (ht : residue L M C.pos t = c₁ (c:k)) :
    ∃ u : (R L M)ˣ, residue L M C.pos u = 1 ∧ C.z c * u = t := by
  refine ⟨(C.z c)⁻¹*t,?_,mul_inv_cancel_left _ _⟩
  rw [Units.val_mul,map_mul,ht,← C.z_res,← map_mul,← Units.val_mul,inv_mul_cancel,
    Units.val_one,map_one]

theorem E_deep (c : kˣ) (t : (R L M)ˣ) (ht : residue L M C.pos t = c₁ (c:k)) :
    C.E t ∈ C.deep := by
  obtain ⟨u,hu,he⟩ := C.center_factor c t ht
  exact ⟨c,C.E u,C.E_principal u hu,by rw [Z,MonoidHom.comp_apply,← map_mul,he]⟩

theorem principal_part (d : ℕ) (hd : d ≤ M) (hd' : 1 ≤ d)
    (x : C.H) (hx : x.val ∈ principal F M d hd) : x ∈ C.part d hd := by
  refine ⟨principal_mem F L M d hd C.D hx,?_⟩
  have h : reduction F M d hd x.val = reduction F M d hd 1 := by
    rw [map_one]
    exact hx
  have h' := reduction_le F M d hd hd' h
  rw [map_one] at h'
  exact h'

theorem part_product (d : ℕ) (hd : d ≤ M) (hd' : 1 ≤ d) (h : C.H) :
    h ∈ C.part d hd ↔ ∃ t : (R L M)ˣ, residue L M C.pos t = 1 ∧
      ∃ u ∈ principal F M d hd, h.val = C.D.embed t * u := by
  constructor
  · intro hh
    obtain ⟨t,u,hu,he⟩ := (level_product F L M d hd C.D h.val).mp hh.1
    refine ⟨t,?_,u,hu,he⟩
    have hu' : reduction F M d hd u = reduction F M d hd 1 := by rw [map_one]; exact hu
    have hr := reduction_le F M d hd hd' hu'
    have hv : reduction F M 1 C.pos h.val = 1 := hh.2
    rw [he,map_mul,hr,map_one,mul_one] at hv
    have ht : ScalarAt F M C.pos (C.D.embed t) 1 := by
      rw [← map_one (reduction F M 1 C.pos),reduction_one] at hv
      simpa [ScalarAt] using hv
    simpa using (embed_scalar F L M C.g C.hdeg C.hres C.he C.hg C.pos t 1).mp ht
  · rintro ⟨t,ht,u,hu,he⟩
    refine ⟨(level_product F L M d hd C.D h.val).mpr ⟨t,u,hu,he⟩,?_⟩
    have hu' : reduction F M d hd u = reduction F M d hd 1 := by rw [map_one]; exact hu
    have hr := reduction_le F M d hd hd' hu'
    change reduction F M 1 C.pos h.val = 1
    rw [he,map_mul,hr,map_one,mul_one]
    exact (C.E_principal t ht).2

end Chart
end
end GL3LLC.LocalUnram.Skew

