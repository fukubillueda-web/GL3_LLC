import GL3LLC.LocalSkewBridge

/-!
# Constructing the scalar induction table

The input consists of an induced action in a coset basis, its central
character and its principal restriction. The Fourier phases, scalar
coordinates, their depth and the equality of the torus twists are proved
for the concrete ring of integers and its quotients.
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



open LocalWeil ArtinTraceCharacter

attribute [local instance] DVR.fintypeR

def matrices (c : kˣ) : Finset (GM F M) :=
  Finset.univ.filter fun x => Top.matrixRes F M C.two x = (c:k) • (1:Matrix3 k)

def scalarSet (c : kˣ) : Finset C.H := Finset.univ.filter fun h => ScalarAt F M C.pos h.val c

omit [Module.Finite F L] [IsGalois F L] in
theorem matrices_iff (c : kˣ) (x : GM F M) : x ∈ C.matrices c ↔ ScalarAt F M C.pos x c := by
  rw [matrices,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rfl

theorem scalarSet_iff (c : kˣ) (h : C.H) : h ∈ C.scalarSet c ↔ ScalarAt F M C.pos h.val c := by
  rw [scalarSet,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

def splitHom : C.H →* Matrix3 (R L M) :=
  C.D.split.toMonoidHom.comp ((Units.coeHom _).comp C.H.subtype)

variable (χ : LocalQuasiCharData L) (C : Chart F L r χ.conductor)

local notation "m₀" => LocalQuasiCharData.conductor χ

def points (c : kˣ) : Finset (Torus L χ) :=
  Finset.univ.filter fun t => Top.residue L m₀ C.two (Top.coordinate L χ t) = c₁ (c:k)

omit [Module.Finite F L] in
theorem points_iff (c : kˣ) (t : Torus L χ) :
    t ∈ C.points χ c ↔ residue L m₀ C.pos (torus L χ C.pos t) = c₁ (c:k) := by
  rw [points,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rfl

variable (π : Fˣ) (hπ : ord F (π:F) = 1) (ψ : LocalAddCharData F) (hψ : ψ.conductor = 0)
  (ξ : ContinuousQuasiChar L) (hξ : (canonicalLocalQuasiCharData L ξ).conductor = r)
  (ν : ContinuousQuasiChar F) (hν : (canonicalLocalQuasiCharData F ν).conductor ≤ χ.conductor)
  (hχ : χ.character = ξ * ν.compNorm)
  (η : R L χ.conductor →* ℂ) (hη : ∀ u : unitFiltration F 0, η (unitMap F L χ.conductor u) = (ν u.val:ℂ)⁻¹)
  (ρ : FDRep ℂ (GM F χ.conductor))

local notation "W₀" => DVR.window F L (LocalQuasiCharData.conductor χ)
  C.g C.hdeg C.hres C.he C.hg C.two η
local notation "δ₀" => determinant F (LocalQuasiCharData.conductor χ) C.pos ν hν
local notation "ξ₀" => inverse L (LocalQuasiCharData.conductor χ) C.pos ξ (hξ.le.trans C.hm.le)

set_option maxHeartbeats 2000000 in
include hχ hη in
theorem table (A : C.Realization ξ₀ δ₀ ρ) (c : kˣ) :
    Nonempty (InducingTable (residueCard F) r m₀ (matrixPhase F m₀ π ψ 0)
      ρ.character (torusPhase L χ (traceAddCharData F L ψ)
        (denominator F L C.he π hπ χ ψ hψ))
      (fun t => (quasiCharOnUnitQuotient χ t:ℂ)⁻¹) (C.matrices c) (C.points χ c) W₀) := by
  obtain ⟨P⟩ := A.principalCharacter C (fun hr => C.level_one_trivial ξ (hξ.trans hr))
  refine ⟨{
    I := A.A.I
    H := C.H
    embed := C.H.subtype
    injective := Subtype.val_injective
    rep := A.A.rep
    B := C.scalarSet c
    mem := ?_
    split := C.splitHom
    torus := torus L χ C.pos
    torus_injective := (torus L χ C.pos).injective
    decomp := fun v => C.E (torus L χ C.pos v.1) * C.trans v.2.1 v.2.2
    in_scalar := ?_
    spans := ?_
    mult := fun t => C.E (torus L χ C.pos t)
    transverse := C.trans
    product := fun _ _ _ _ _ _ => rfl
    diagonal := fun _ _ => C.E_split _
    off := ?_
    ψ := C.fourier π ψ
    phase := fun h => C.phase π ψ h.val
    phase_t := C.torus_fourier π hπ ψ hψ χ
    θ₀ := fun t => ξ₀ (torus L χ C.pos t)
    norm_twist := C.inverse_twist χ ξ (hξ.le.trans C.hm.le) ν hχ η hη
    τ := A.A.character
    shallow := C.shallow
    deep := C.deep
    nested := C.nested_center
    on_torus := ?_
    on_transverse := ?_
    deep_iff := ?_
    η := P.extend
    restriction := P.restriction A
    multiplicative := P.multiply
    torus_value := ?_
    β := P.β
    additive := C.extend P.add
    trivial := ?_
    linear := ?_
    induction := ?_
  }⟩
  · intro i h
    rw [C.matrices_iff,C.scalarSet_iff,conj_scalar]
    rfl
  · intro t ht x hx y hy
    exact (C.scalarSet_iff _ _).mpr (C.scalar_mem _ _ ((C.points_iff χ c t).mp ht)
      ((C.in_ball _ _).mp hx) ((C.in_ball _ _).mp hy))
  · intro h hh
    obtain ⟨t,ht,x,hx,y,hy,he⟩ := C.scalar_span c h ((C.scalarSet_iff _ _).mp hh)
    obtain ⟨t,rfl⟩ := (torus L χ C.pos).surjective t
    exact ⟨t,(C.points_iff _ _ _).mpr ht,x,hx,y,hy,he⟩
  · intro x hx y hy
    exact C.trans_split ((C.in_ball _ _).mp hx) ((C.in_ball _ _).mp hy)
  · intro t ht
    exact C.E_deep c _ ((C.points_iff _ _ _).mp ht)
  · intro x hx y hy
    exact C.trans_shallow ((C.in_ball _ _).mp hx) ((C.in_ball _ _).mp hy)
  · intro x hx y hy
    exact C.trans_deep ((C.in_ball _ _).mp hx) ((C.in_ball _ _).mp hy)
  · intro t ht
    exact P.value c _ ((C.points_iff _ _ _).mp ht)
  · change C.extend P.add 0 = 1
    rw [← map_zero C.D.i, C.extend_base,AddChar.map_zero_eq_one]
  · intro x hx y hy h
    refine (P.linear_ext _ (C.trans_K ((C.in_ball _ _).mp hx) ((C.in_ball _ _).mp hy) h)).trans ?_
    exact (C.extend_mul P.add P.β (C.trans x y).val.val).symm
  · intro a
    rw [A.A.formula]
    have hv (h : C.H) : δ₀ h.val = η (C.splitHom h).det :=
      determinant_split F L m₀ C.g C.hdeg C.hres C.he C.hg C.pos ν hν η hη h.val
    simp_rw [hv]
    rfl

end Chart
end
end GL3LLC.LocalUnram.Skew

