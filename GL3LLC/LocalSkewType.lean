import GL3LLC.LocalSkewCross

/-!
# The classical local restriction and its consequences

The positive-depth input concerns only U_L¹ K^h and U_L¹ K^j and
the prescribed character on the two factors. On K^j the formula is
written in the original matrix coordinates over the base ring.
The level-one analogue follows from inflation and the conductor.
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



variable (χ : (R L M)ˣ →* ℂ) (δ : GM F M →* ℂ) (ρ : FDRep ℂ (GM F M))

abbrev Model := Induced C.H (reduction F M r C.hm.le) δ ρ

/-- Restriction of the inducing representation on the principal group.
The scalar-residue set and transverse coordinates do not occur here. -/
structure PrincipalCharacter (χ : (R L M)ˣ →* ℂ)
    {δ : GM F M →* ℂ} {ρ : FDRep ℂ (GM F M)} (A : C.Model δ ρ) where
  ζ : C.H → ℂ
  β : R L M
  add : AddChar (R F M) ℂ
  character : ∀ a ∈ C.U, A.character a = if a ∈ C.V then (A.n:ℂ) * ζ a else 0
  mul : ∀ a ∈ C.V, ∀ b ∈ C.V, ζ (a*b) = ζ a * ζ b
  torus : ∀ t : (R L M)ˣ, residue L M C.pos t = 1 → ζ (C.E t) = χ t
  linear : ∀ a : C.H, a.val ∈ principal F M (upper r) C.hi_le →
    ζ a = add (C.D.mult β * (a.val.val-1)).trace

/-- Finite local model, expressed by the action of an induced
representation and the central and principal restrictions. -/
structure Realization (χ : (R L M)ˣ →* ℂ) (δ : GM F M →* ℂ)
    (ρ : FDRep ℂ (GM F M)) where
  A : C.Model δ ρ
  center : ∀ z : (R F M)ˣ, A.τ (C.E (central F L M C.he z)) =
    χ (central F L M C.he z) • (1 : Matrix (Fin A.n) (Fin A.n) ℂ)
  positive : 1 < r → Nonempty (C.PrincipalCharacter χ A)

omit [Module.Finite F L] [IsGalois F L] in
theorem level_one_trivial (ξ : ContinuousQuasiChar L)
    (hξ : (canonicalLocalQuasiCharData L ξ).conductor = 1)
    (t : (R L M)ˣ) (ht : residue L M C.pos t = 1) :
    inverse L M C.pos ξ (hξ.le.trans C.pos) t = 1 := by
  let u := liftUnit L M C.pos t
  have hh : residueMap L u = 1 := by
    rw [← residue_red L M C.pos,show red L M u = t.val from red_unit L M C.pos t,ht]
  have hu : ((unitGroupMulEquivRingOfIntegers L).symm u).val ∈ unitFiltration L 1 := by
    rw [mem_unitFiltration_succ_iff_sub_mem_lattice]
    have he : residueMap L (u.val - 1) = 0 := by rw [map_sub,hh,map_one,sub_self]
    exact (residueMap_eq_zero_iff L _).mp he
  have he := (canonicalLocalQuasiCharData L ξ).isConductor.trivial _
    (unitFiltration_antitone L hξ.le hu)
  change (ξ ((unitGroupMulEquivRingOfIntegers L).symm u).val:ℂ)⁻¹ = _
  change ξ _ = 1 at he
  rw [he,Units.val_one,inv_one]

theorem model_dim (A : C.Model δ ρ) : A.character 1 = (A.n:ℂ) := by
  simp [Induced.character]

theorem level_one (A : C.Model δ ρ) (hr : r = 1)
    (ht : ∀ t : (R L M)ˣ, residue L M C.pos t = 1 → χ t = 1) :
    Nonempty (C.PrincipalCharacter χ A) := by
  refine ⟨⟨fun _ => 1,0,1,?_,?_,?_,?_⟩⟩
  · intro a ha
    have hv : a ∈ C.V := by
      have he : upper r = lower r := by rw [hr]; decide
      exact ⟨(level_le F L M (lower r) C.lo_le C.D he.le) ha.1,ha.2⟩
    have hk : reduction F M r C.hm.le a.val = reduction F M r C.hm.le (1:C.H).val := by
      have h := reduction_le F M 1 C.pos hr.le (X := a.val) (Y := 1)
        (by rw [map_one]; exact ha.2)
      exact h
    rw [if_pos hv, mul_one,← C.model_dim δ ρ A,Induced.character,Induced.character,A.level a 1 hk]
  · intros; exact (one_mul _).symm
  · exact fun t hu => (ht t hu).symm
  · intros; rfl

variable {χ δ ρ}

theorem Realization.principalCharacter (D : C.Realization χ δ ρ)
    (h : r = 1 → ∀ t : (R L M)ˣ, residue L M C.pos t = 1 → χ t = 1) :
    Nonempty (C.PrincipalCharacter χ D.A) := by
  have := C.hr
  by_cases hr : r = 1
  · exact C.level_one χ δ ρ D.A hr (h hr)
  exact D.positive (by omega)

theorem Realization.central_value (D : C.Realization χ δ ρ) (c : kˣ) (a : C.H) :
    D.A.character (C.Z c * a) = χ (C.z c) * D.A.character a := by
  have h : D.A.τ (C.Z c) = χ (C.z c) • (1 : Matrix (Fin D.A.n) (Fin D.A.n) ℂ) :=
    D.center (unitLift F M c)
  rw [Induced.character,Induced.character,map_mul,h,Matrix.smul_mul,one_mul,Matrix.trace_smul,
    smul_eq_mul]

namespace PrincipalCharacter

variable {C} {A : C.Model δ ρ} (P : C.PrincipalCharacter χ A)

def extend : C.H → ℂ := Central.extend C.Z C.V (χ.comp C.z) P.ζ

theorem restriction (D : C.Realization χ δ ρ) (P : C.PrincipalCharacter χ D.A) :
    ∀ a ∈ C.shallow, D.A.character a =
      if a ∈ C.deep then D.A.character 1 * P.extend a else 0 := by
  apply Central.restriction C.Z C.Z_comm C.U C.V C.separated C.nested (χ.comp C.z)
    P.ζ D.A.character (D.central_value C)
  rw [C.model_dim]
  exact P.character

theorem multiply : ∀ a ∈ C.deep, ∀ b ∈ C.deep, P.extend (a*b) = P.extend a * P.extend b :=
  Central.multiplicative C.Z C.Z_comm C.U C.V C.separated C.nested (χ.comp C.z) P.ζ P.mul

theorem value (c : kˣ) (t : (R L M)ˣ) (ht : residue L M C.pos t = c₁ (c:k)) :
    P.extend (C.E t) = χ t := by
  obtain ⟨u,hu,he⟩ := C.center_factor c t ht
  rw [← he,map_mul,map_mul]
  change P.extend (C.Z c * C.E u) = _
  rw [extend,Central.extend_eq C.Z C.U C.V C.separated C.nested _ _ c _ (C.E_principal u hu),
    P.torus _ hu]
  rfl

theorem linear_ext (a : C.H) (ha : a.val ∈ principal F M (upper r) C.hi_le) :
    P.extend a = P.add (C.D.mult P.β * (a.val.val-1)).trace := by
  have hu : 1 ≤ upper r := le_trans (le_max_left _ _) C.bounds
  rw [extend,Central.principal C.Z C.U C.V C.separated C.nested _ _
    (C.principal_part _ C.hi_le hu a ha),P.linear a ha]

end PrincipalCharacter
end Chart
end
end GL3LLC.LocalUnram.Skew

