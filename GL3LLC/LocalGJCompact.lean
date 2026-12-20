import GL3LLC.LocalGJCosets
import Mathlib.RepresentationTheory.Character

/-!
# The trace coefficient from compact induction

For an open subgroup, compact support modulo that subgroup means finite
support on its coset space. We construct the identity-coset inclusion
and evaluation maps on the induced functions. For the subgroup F×K
we prove smoothness of the resulting linear functionals using the open
congruence kernel. The inverse argument converts the trace on the
inducing space to the character of its contragredient.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalUnram

open GodementJacquet RankThree
open scoped Classical

noncomputable section

namespace Compact

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    {H : Subgroup G} (τ : Representation ℂ H W)

def FiniteMod (H : Subgroup G) (f : G → W) : Prop :=
  ∃ S : Finset G, ∀ g, f g ≠ 0 → ∃ h : H, ∃ x ∈ S, g = h.val * x

/-- Vector-valued compact induction in the right translation convention. -/
def space : Submodule ℂ (G → W) where
  carrier := {f | (∀ (h : H) (g : G), f (h.val*g) = τ h (f g)) ∧ FiniteMod H f}
  zero_mem' := ⟨by simp,∅,by simp⟩
  add_mem' := by
    rintro f g ⟨hf,S,hS⟩ ⟨hg,T,hT⟩
    refine ⟨?_,S ∪ T,?_⟩
    · intro h x
      simp only [Pi.add_apply,hf,hg,map_add]
    · intro x hx
      by_cases h : f x = 0
      · obtain ⟨i,y,hy,he⟩ := hT x (by simpa [h] using hx)
        exact ⟨i,y,Finset.mem_union_right _ hy,he⟩
      · obtain ⟨i,y,hy,he⟩ := hS x h
        exact ⟨i,y,Finset.mem_union_left _ hy,he⟩
  smul_mem' := by
    rintro c f ⟨hf,S,hS⟩
    refine ⟨?_,S,?_⟩
    · intro h x
      simp only [Pi.smul_apply,hf,map_smul]
    · exact fun x hx => hS x fun he => hx (by simp [he])

theorem translate_mem (g : G) (f : space τ) :
    (fun x => f.val (x*g)) ∈ space τ := by
  obtain ⟨hf,S,hS⟩ := f.property
  refine ⟨fun i x => ?_,S.image (fun y => y*g⁻¹),?_⟩
  · simp only [mul_assoc,hf]
  · intro x hx
    obtain ⟨i,y,hy,he⟩ := hS (x*g) hx
    exact ⟨i,y*g⁻¹,Finset.mem_image.mpr ⟨y,hy,rfl⟩,
      by rw [← mul_assoc,← he,mul_inv_cancel_right]⟩

def rep : Representation ℂ G (space τ) where
  toFun g :=
    { toFun := fun f => ⟨_,translate_mem τ g f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' := fun g h => LinearMap.ext fun f =>
    Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

def supported (v : W) (g : G) : W := if h : g ∈ H then τ ⟨g,h⟩ v else 0

theorem supported_mem (v : W) : supported τ v ∈ space τ := by
  refine ⟨?_,{1},?_⟩
  · intro i g
    by_cases h : g ∈ H
    · rw [supported,dif_pos (H.mul_mem i.property h),supported,dif_pos h]
      exact congrArg (fun f : Module.End ℂ W => f v) (map_mul τ i ⟨g,h⟩)
    · have h' : i.val*g ∉ H := fun he => h (by simpa using H.mul_mem (H.inv_mem i.property) he)
      rw [supported,dif_neg h',supported,dif_neg h,map_zero]
  · intro g hg
    have h : g ∈ H := by_contra fun he => hg (dif_neg he)
    exact ⟨⟨g,h⟩,1,Finset.mem_singleton_self _,(mul_one g).symm⟩

def insert : W →ₗ[ℂ] space τ where
  toFun v := ⟨supported τ v,supported_mem τ v⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    funext g
    change supported τ (v+w) g = supported τ v g + supported τ w g
    unfold supported
    split <;> simp
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext g
    change supported τ (c • v) g = c • supported τ v g
    unfold supported
    split <;> simp

def ev : space τ →ₗ[ℂ] W where
  toFun f := f.val 1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem ev_insert (v : W) : ev τ (insert τ v) = v := by
  change supported τ v 1 = v
  rw [supported,dif_pos H.one_mem]
  exact congrArg (fun f : Module.End ℂ W => f v) (map_one τ)

theorem ev_translate (g : G) (f : space τ) : ev τ (rep τ g f) = f.val g :=
  congrArg f.val (one_mul g)

theorem ev_equivariant (h : H) (f : space τ) :
    ev τ (rep τ h.val f) = τ h (ev τ f) := by
  rw [ev_translate]
  change f.val h.val = τ h (f.val 1)
  simpa only [mul_one] using f.property.1 h 1

theorem ev_off (g : G) (hg : g ∉ H) (v : W) :
    ev τ (rep τ g (insert τ v)) = 0 := by
  rw [ev_translate]
  exact dif_neg hg

end Compact

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace Compact

def centerK : Subgroup (Group3 F) where
  carrier := {g | ∃ (u : Fˣ) (k : K F), g = scalar F u * includeK F k}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u,k,rfl⟩ ⟨v,l,rfl⟩
    exact ⟨u*v,k*l,by
      rw [map_mul,map_mul,mul_assoc,← mul_assoc (includeK F k),← GJ.scalar_commute]
      simp only [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨u,k,rfl⟩
    exact ⟨u⁻¹,k⁻¹,by rw [GJ.scalar_commute F u,mul_inv_rev,map_inv,map_inv]⟩

def incl : K F →* centerK F :=
  (includeK F).codRestrict (centerK F) fun k => ⟨1,k,by simp⟩

def kernel (M : ℕ) : Subgroup (Group3 F) := (reduce F M).ker.map (includeK F)

theorem kernel_open {M : ℕ} (hm : 0 < M) : IsOpen (kernel F M : Set (Group3 F)) := by
  have he : (kernel F M : Set (Group3 F)) = GJ.fiber F (1 : GM F M) := by
    ext g
    rw [GJ.mem_fiber F hm]
    exact ⟨fun ⟨k,hk,h⟩ => ⟨k,h,hk⟩,fun ⟨k,h,hk⟩ => ⟨k,hk,h⟩⟩
  rw [he]
  exact GJ.fiber_open F _

theorem centerK_open : IsOpen (centerK F : Set (Group3 F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((kernel_open F (M := 1) (by decide)).mem_nhds
    (kernel F 1).one_mem) ?_
  rintro _ ⟨k,_,rfl⟩
  exact (incl F k).property

end Compact

/-- Classical compact-induction realization. `V` is the finite dual type,
so the inducing representation restricts to the inflation of `Representation.dual V.ρ`.
The extension to the centre is part of the inducing data. -/
def Model (a : AutoClass F) {M : ℕ} (V : FDRep ℂ (GM F M)) : Prop :=
  ∃ τ : Representation ℂ (Compact.centerK F) (Module.Dual ℂ V),
    (∀ k : K F, τ (Compact.incl F k) = Representation.dual V.ρ (reduce F M k)) ∧
    Nonempty (Representation.Equiv a.out.rep (Compact.rep τ))

namespace Model

open Compact

variable {F} {a : AutoClass F} {M : ℕ} {V : FDRep ℂ (GM F M)}

/-- The coefficient functional for each vector in the finite dual basis
is fixed by the open congruence kernel. -/
theorem smooth_ev
    (τ : Representation ℂ (centerK F) (Module.Dual ℂ V))
    (hτ : ∀ k : K F, τ (incl F k) = Representation.dual V.ρ (reduce F M k))
    (e : Representation.Equiv a.out.rep (rep τ)) (g : Group3 F) (hg : g ∈ kernel F M)
    (w : a.out.space) :
    ev τ (e.toLinearEquiv (a.out.rep g w)) = ev τ (e.toLinearEquiv w) := by
  obtain ⟨k,hk,rfl⟩ := hg
  have he : e.toLinearEquiv (a.out.rep (includeK F k) w) =
      rep τ (includeK F k) (e.toLinearEquiv w) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _
  rw [he,show includeK F k = (incl F k).val from rfl,ev_equivariant,hτ,MonoidHom.mem_ker.mp hk,
    map_one,Module.End.one_apply]

/-- Sum the diagonal matrix coefficients. Evaluating at the inverse
matrix on K takes the trace of the dual action at the inverse reduction,
which equals the character of V at the reduction itself. -/
theorem coefficient (h : Model F a V) (hm : 0 < M) :
    CompactCoefficient F a V.character := by
  obtain ⟨τ,hτ,⟨e⟩⟩ := h
  let W := Module.Dual ℂ V
  let b := Module.finBasis ℂ W
  let f := fun (i : Fin (Module.finrank ℂ W)) (g : Group3 F) =>
    b.coord i (ev τ (rep τ g (insert τ (b i))))
  refine ⟨Module.finrank ℂ W,f,?_,?_,?_⟩
  · intro i
    let v := e.toLinearEquiv.symm (insert τ (b i))
    let l := (b.coord i).comp ((ev τ).comp e.toLinearEquiv.toLinearMap)
    refine ⟨v,l,?_,kernel F M,kernel_open F hm,?_⟩
    · intro g
      have he : e.toLinearEquiv (a.out.rep g v) = rep τ g (e.toLinearEquiv v) :=
        Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _
      change f i g = b.coord i (ev τ (e.toLinearEquiv (a.out.rep g v)))
      rw [he,show e.toLinearEquiv v = insert τ (b i) from e.toLinearEquiv.apply_symm_apply _]
    · intro g hg w
      exact congrArg (b.coord i) (smooth_ev (a := a) τ hτ e g hg w)
  · intro g hg
    change g ∈ centerK F
    by_contra hn
    apply hg
    exact Finset.sum_eq_zero fun i _ => by simp only [f,ev_off τ g hn,map_zero]
  · intro k
    have hv (i) : f i (includeK F k)⁻¹ =
        b.coord i (Representation.dual V.ρ (reduce F M k)⁻¹ (b i)) := by
      unfold f
      rw [← map_inv,show includeK F k⁻¹ = (incl F k⁻¹).val from rfl,ev_equivariant,
        ev_insert,hτ,map_inv]
    calc
      _ = LinearMap.trace ℂ W (Representation.dual V.ρ (reduce F M k)⁻¹) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ b]
        simp only [hv, Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,
          Module.Basis.coord_apply]
      _ = V.character (reduce F M k) := by
        have he := FDRep.char_dual V (reduce F M k)⁻¹
        rw [inv_inv] at he
        exact he

end Model

end
end GL3LLC.LocalUnram
