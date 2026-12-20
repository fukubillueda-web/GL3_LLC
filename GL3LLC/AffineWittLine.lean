import GL3LLC.AffineWittTrace
import GL3LLC.AffineWittCover

/-!
# Arithmetic Frobenius calculation on the Witt torsor

A translation is a morphism of the finite étale cover by the
universal property of the equation. Differences of lifts therefore
commute with every path. Telescoping identifies the displacement
of geometric Frobenius with the absolute Witt trace, with the sign
chosen for the positive additive character.
-/

namespace GL3LLC.AffineEtale.ASW

open WittPolar
noncomputable section

variable {R : Type} [CommRing R] [CharP R 3] {d : ℕ} {a : W d R}

structure Solution (a : W d R) where
  A : Cover R
  [char : CharP A.S 3]
  z : W d A.S
  eq : F d A.S z - z = mapW d (algebraMap R A.S) a
  lift : ∀ (S : Type) [CommRing S] [Algebra R S] [CharP S 3] (x : W d S),
    F d S x - x = mapW d (algebraMap R S) a →
      ∃! t : A.S →ₐ[R] S, mapW d t.toRingHom z = x
  points : ∀ p : Point R, Nonempty (Fiber p A)

attribute [instance] Solution.char

namespace Solution

variable [IsDomain R] (D : Solution a) {x y : Point R}

local instance pointChar (x : Point R) : CharP x.Ω 3 :=
  CharP.of_ringHom_of_ne_zero x.map 3 (by decide)

def coord (b : Fiber x D.A) : W d x.Ω := mapW d b.toRingHom D.z

theorem equation (b : Fiber x D.A) :
    F d x.Ω (D.coord b) - D.coord b = mapW d x.map a := by
  unfold coord
  rw [F_map,← map_sub,D.eq]
  ext1 i
  exact b.commutes _

omit [CharP R 3] [IsDomain R] in
theorem translate (t : W d (ZMod 3)) :
    ∃ h : D.A.S →ₐ[R] D.A.S, mapW d h.toRingHom D.z = D.z + constW D.A.S d t := by
  apply ExistsUnique.exists
  apply D.lift
  rw [map_add,F_constW,add_sub_add_right_eq_sub,D.eq]

theorem coord_injective (x : Point R) :
    Function.Injective (D.coord (x := x)) := by
  intro b c h
  exact (D.lift x.Ω (D.coord c) (D.equation c)).unique h rfl

theorem exists_delta (b c : Fiber x D.A) :
    ∃ t : W d (ZMod 3), constW x.Ω d t = D.coord b - D.coord c := by
  apply fixed
  rw [map_sub,← sub_eq_zero,sub_sub_sub_comm,D.equation,D.equation,sub_self]

def delta (b c : Fiber x D.A) : W d (ZMod 3) := (D.exists_delta b c).choose

theorem delta_spec (b c : Fiber x D.A) :
    constW x.Ω d (D.delta b c) = D.coord b - D.coord c := (D.exists_delta b c).choose_spec

theorem delta_self (b : Fiber x D.A) : D.delta b b = 0 := by
  apply constW_injective x.Ω
  rw [delta_spec,sub_self,map_zero]

theorem delta_add (b c u : Fiber x D.A) :
    D.delta b c + D.delta c u = D.delta b u := by
  apply constW_injective x.Ω
  rw [map_add,delta_spec,delta_spec,delta_spec,sub_add_sub_cancel]

theorem coord_translate (c : Fiber x D.A) (t : W d (ZMod 3))
    (h : D.A.S →ₐ[R] D.A.S) (hh : mapW d h.toRingHom D.z = D.z + constW D.A.S d t) :
    D.coord (c.comp h) = D.coord c + constW x.Ω d t := by
  have he : D.coord (c.comp h) = mapW d c.toRingHom (mapW d h.toRingHom D.z) := by
    ext1
    rfl
  rw [he,hh,map_add,constW_map]
  rfl

theorem delta_path (p : Path x y) (b c : Fiber x D.A) :
    D.delta (p.app D.A b) (p.app D.A c) = D.delta b c := by
  obtain ⟨h,hh⟩ := D.translate (D.delta b c)
  have he : b = c.comp h := by
    apply D.coord_injective x
    rw [D.coord_translate c _ h hh,delta_spec, add_sub_cancel]
  apply constW_injective y.Ω
  rw [delta_spec,congrArg (p.app D.A) he,p.natural,D.coord_translate _ _ h hh,
    add_sub_cancel_left]

variable {K : Type} [Field K] [Finite K] [CharP K 3]

theorem delta_frobenius (u : R →+* K) (b : Fiber (geometricPoint u) D.A) :
    D.delta b ((frobenius u).app D.A b) = trace K (mapW d u a) := by
  let f := algebraMap K (AlgebraicClosure K)
  let c := (frobenius u).app D.A b
  have he : Fr (degree K) (D.coord c) = D.coord b := by
    ext1 i
    rw [Fr_coeff,← card]
    exact frobenius_apply u D.A b (D.z.coeff i)
  apply trace_unique
  apply mapW_inj f f.injective
  rw [constW_map,← traceSum_map]
  have hd : mapW d f (mapW d u a) = F d (geometricPoint u).Ω (D.coord c) - D.coord c := by
    rw [D.equation]
    ext1
    rfl
  rw [hd]
  have hs := traceSum_sub (degree K) (D.coord c)
  rw [he] at hs
  exact (D.delta_spec b c).trans hs.symm

variable {B : Type*} [CommGroup B] [TopologicalSpace B]

def line (x : Point R) (e : ℂˣ →* B) : Character x B := by
  let b := (D.points x).some
  let χ := fun p : Equiv.Perm (Fiber x D.A) => e (additive d (D.delta b (p b)))
  refine ⟨⟨⟨fun g => χ (g.app D.A),?_⟩,?_⟩,?_⟩
  · change e (additive d (D.delta b b)) = 1
    rw [delta_self, AddChar.map_zero_eq_one,map_one]
  · intro g h
    change e (additive d (D.delta b ((g*h).app D.A b))) =
      e (additive d (D.delta b (g.app D.A b))) * e (additive d (D.delta b (h.app D.A b)))
    rw [Loop.mul_app,← delta_add _ _ (g.app D.A b),delta_path,AddChar.map_add_eq_mul,map_mul]
  · letI : TopologicalSpace (Equiv.Perm (Fiber x D.A)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber x D.A)) := ⟨rfl⟩
    exact Continuous.comp (f := fun g : Loop x => g.app D.A) (g := χ)
      continuous_of_discreteTopology (Loop.continuous_app x D.A)

theorem line_value (x : Point R) (e : ℂˣ →* B) (u : R →+* K) :
    (D.line x e).value u = e (additive d (trace K (mapW d u a))) := by
  obtain ⟨p⟩ := path_exists x (geometricPoint u)
  let b := (D.points x).some
  rw [Character.value_eq _ _ p]
  change e (additive d (D.delta b ((p.app D.A).symm
    ((frobenius u).app D.A (p.app D.A b))))) = _
  rw [← D.delta_path p,Equiv.apply_symm_apply,D.delta_frobenius]

end Solution

open Polynomial

theorem weilLine {k : Type} [Field k] [CharP k 3] {n : ℕ} (w : W (n+1) k[X])
    {B : Type*} [CommGroup B] [TopologicalSpace B] (e : ℂˣ →* B) :
    WeilLine (k := k) (fun L _ _ _ y => e (additive (n+1) (trace L (mapW (n+1) y w)))) := by
  obtain ⟨A,z,p,hz,hu,hf⟩ := torsor n w
  let D : Solution w := ⟨A,z,hz,hu,hf⟩
  apply (WeilLine.of_character (D.line (genericPoint k[X]) e)).congr
  exact fun _ _ _ _ y => D.line_value _ e y

end
end GL3LLC.AffineEtale.ASW
