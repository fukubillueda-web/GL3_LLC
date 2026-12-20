import GL3LLC.LocalSkewGroups

/-!
# Transverse elements of the inducing subgroup

A split matrix with diagonal one belongs to the deep scalar subgroup
exactly when both off-diagonal parameters are deep. In this case it
belongs to the deep principal congruence subgroup itself.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram.Skew

noncomputable section
open DVR
open scoped Matrix Classical

namespace Chart

variable {F L : Type} [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
  {r M : ℕ} (C : Chart F L r M)

local notation "k" => ResidueField F
local notation "l" => ResidueField L
local notation "c₁" => algebraMap (ResidueField F) (ResidueField L)



attribute [local instance] DVR.fintypeR

abbrev J := jet F L M C.g C.hres

omit [IsGalois F L] in
theorem in_ball (d : ℕ) (x : R L M) : x ∈ C.J.ball d ↔ d ≤ depth L M x := by
  simp only [Jet.ball,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem cross_exists {x y : R L M} (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    ∃ h : C.H, h.val.val = C.D.cross x y := by
  have hx₁ : 1 ≤ depth L M x := le_trans (le_max_left _ _) hx
  have hy₁ : 1 ≤ depth L M y := le_trans (le_max_left _ _) hy
  let a := (cross_unit F L M C.g C.hdeg C.hres C.he C.hg C.pos hx₁ hy₁).unit
  have ha : a ∈ C.H := (off_level F L M C.g C.hdeg C.hres C.he C.hg
    _ C.half_le a x y (C.D.split_cross x y)).mpr
    ⟨le_trans (le_max_right _ _) hx,le_trans (le_max_right _ _) hy⟩
  exact ⟨⟨a,ha⟩,rfl⟩

def trans (x y : R L M) : C.H :=
  if h : lower r ≤ depth L M x ∧ lower r ≤ depth L M y then
    (C.cross_exists h.1 h.2).choose else 1

variable {x y : R L M}

theorem trans_val (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    (C.trans x y).val.val = C.D.cross x y := by
  rw [trans,dif_pos (And.intro hx hy)]
  exact (C.cross_exists hx hy).choose_spec

theorem trans_split (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    C.D.split (C.trans x y).val.val = off C.D.σ x y := by
  rw [C.trans_val hx hy,Frame.split_cross]

theorem trans_principal (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y)
    {d : ℕ} (hd : d ≤ M) (hx' : d ≤ depth L M x) (hy' : d ≤ depth L M y) :
    (C.trans x y).val ∈ principal F M d hd := by
  apply Units.ext
  change (proj F M d hd).mapMatrix (C.trans x y).val.val = 1
  rw [C.trans_val hx hy]
  exact cross_proj F L M C.g C.hdeg C.hres C.he C.hg d hd hx' hy'

theorem trans_U (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    C.trans x y ∈ C.U :=
  C.principal_part _ C.lo_le (le_max_left _ _) _ (C.trans_principal hx hy C.lo_le hx hy)

theorem trans_shallow (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    C.trans x y ∈ C.shallow := Central.right _ _ _ (C.trans_U hx hy)

theorem trans_deep (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    C.trans x y ∈ C.deep ↔ upper r ≤ depth L M x ∧ upper r ≤ depth L M y := by
  rw [deep,Central.test _ _ C.U C.V C.separated C.nested (C.trans_U hx hy)]
  have hl := off_level F L M C.g C.hdeg C.hres C.he C.hg _ C.hi_le
    (C.trans x y).val x y (C.trans_split hx hy)
  exact ⟨fun h => hl.mp h.1,fun h => ⟨hl.mpr h,(C.trans_U hx hy).2⟩⟩

theorem trans_K (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y)
    (h : C.trans x y ∈ C.deep) : (C.trans x y).val ∈ principal F M (upper r) C.hi_le :=
  C.trans_principal hx hy C.hi_le ((C.trans_deep hx hy).mp h).1 ((C.trans_deep hx hy).mp h).2

theorem scalar_mem (c : kˣ) (t : (R L M)ˣ) (ht : residue L M C.pos t = c₁ (c:k))
    (hx : lower r ≤ depth L M x) (hy : lower r ≤ depth L M y) :
    ScalarAt F M C.pos (C.E t * C.trans x y).val c := by
  have hu := (C.trans_U hx hy).2
  have h : reduction F M 1 C.pos (C.trans x y).val = 1 := hu
  rw [scalar_iff,Subgroup.coe_mul,map_mul,h,mul_one,C.E_coe,← scalar_iff]
  exact (embed_scalar F L M C.g C.hdeg C.hres C.he C.hg C.pos t c).mpr ht

theorem scalar_span (c : kˣ) (h : C.H) (hc : ScalarAt F M C.pos h.val c) :
    ∃ t : (R L M)ˣ, residue L M C.pos t = c₁ (c:k) ∧
    ∃ x ∈ C.J.ball (lower r), ∃ y ∈ C.J.ball (lower r), C.E t * C.trans x y = h := by
  obtain ⟨t,ht,x,y,hx,hy,he⟩ := span F L M C.g C.hdeg C.hres C.he C.hg C.pos
    _ C.half_le h.val h.property c hc
  refine ⟨t,ht,x,(C.in_ball _ _).mpr hx,y,(C.in_ball _ _).mpr hy,?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul,Units.val_mul,C.trans_val hx hy]
  exact he.symm

end Chart
end
end GL3LLC.LocalUnram.Skew

