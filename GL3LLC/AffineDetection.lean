import GL3LLC.AffineBaseChange
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.DenseEmbedding
/-!
# Detection on the affine line

We use classical path existence for connected affine schemes, the
surjection from the generic point of a normal integral scheme and
arithmetic Chebotarev **on the open**. The surjection from the open
to the whole line and the detection of characters are deductions.
-/

open Polynomial
namespace GL3LLC.AffineEtale
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R] {k : Type} [Field k] [Finite k]

/-- Stacks, Theorem 58.6.2(2), for the spectrum of a domain. -/
axiom path_exists {R : Type} [CommRing R] [IsDomain R] (x y : Point R) : Nonempty (Path x y)

/-- Stacks, proof of Proposition 58.11.3. On a normal integral
scheme the absolute Galois group of its function field maps onto
the fundamental group with geometric generic base point. -/
axiom generic_surjective (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    Function.Surjective (galoisLoop (algebraMap R (FractionRing R)))

omit [IsDomain R] in
def closedFrobenii (x : Point R) : Set (Loop x) :=
  {g | ∃ (K : Type) (_ : Field K) (_ : Finite K) (y : R →+* K),
    Function.Surjective y ∧ ∃ p : Path x (geometricPoint y),
      Loop.transport p (frobenius y) = g}

/-- Arithmetic Chebotarev as used in Laumon 1987, p. 138.
The open D(H) is smooth and geometrically connected. -/
axiom chebotarev (k : Type) [Field k] [Finite k] (H : k[X]) (hH : H ≠ 0)
    (x : Point (Localization.Away H)) : Dense (closedFrobenii x)

abbrev genericPoint (R : Type) [CommRing R] [IsDomain R] :=
  geometricPoint (algebraMap R (FractionRing R))

def awayPoint (H : R) (hH : H ≠ 0) : Localization.Away H →+* FractionRing R :=
  IsLocalization.Away.lift H (g := algebraMap R (FractionRing R))
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hH))

theorem away_comp (H : R) (hH : H ≠ 0) :
    (awayPoint H hH).comp (algebraMap R (Localization.Away H)) =
      algebraMap R (FractionRing R) := by
  ext r
  unfold awayPoint
  exact IsLocalization.Away.lift_eq (S := Localization.Away H)
    (g := algebraMap R (FractionRing R)) H (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (IsFractionRing.injective R (FractionRing R))).mpr hH)) r

omit [IsDomain R] in
theorem restrict_surjective_of_comp {S K : Type} [CommRing S] [Algebra R S] [Field K]
    (y : S →+* K) (h : Function.Surjective (galoisLoop (y.comp (algebraMap R S)))) :
    Function.Surjective (Loop.restrict R (geometricPoint y)) := by
  intro g
  obtain ⟨u,hu⟩ := h g
  exact ⟨galoisLoop y u, (restrict_galois (R := R) y u).trans hu⟩

/-- The generic map factors through the open immersion. -/
theorem open_surjective [IsIntegrallyClosed R] (H : R) (hH : H ≠ 0) :
    Function.Surjective (Loop.restrict R (geometricPoint (awayPoint H hH))) := by
  apply restrict_surjective_of_comp
  rw [away_comp]
  exact generic_surjective R

omit [IsDomain R] in
/-- A closed point of D(H) is closed on the affine line. The inverse
of any nonzero element of a finite subring remains in that subring. -/
theorem restrict_closed {K : Type} [Field K] [Finite K] (H : R)
    (y : Localization.Away H →+* K) (hy : Function.Surjective y) :
    Function.Surjective (y.comp (algebraMap R (Localization.Away H))) := by
  let f := y.comp (algebraMap R (Localization.Away H))
  have hn : f H ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away H) H).map y).ne_zero
  intro b
  obtain ⟨z,rfl⟩ := hy b
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj H z
  have he : y z * f H ^ n = f a := by
    simpa only [map_mul,map_pow,f,RingHom.comp_apply] using congrArg y ha
  let d : f.range := ⟨f H ^ n, H ^ n, map_pow f H n⟩
  have hd : d ≠ 0 := fun h => pow_ne_zero n hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective
    (f := fun t : f.range => t * d) (fun _ _ h => mul_right_cancel₀ hd h)
    ⟨f a,a,rfl⟩
  have hcz : c.val = y z :=
    mul_right_cancel₀ (pow_ne_zero n hn) ((congrArg Subtype.val hc).trans he.symm)
  exact RingHom.mem_range.mp (hcz ▸ c.property : y z ∈ f.range)

variable {B : Type*} [TopologicalSpace B] [CommGroup B] [T2Space B]

/-- Two continuous characters which agree on closed Frobenius classes
of the principal open coincide on the entire fundamental group. -/
theorem detect (H : k[X]) (hH : H ≠ 0) (x : Point k[X])
    (χ ψ : Loop x →* B) (hc : Continuous χ) (hd : Continuous ψ)
    (he : ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K), Function.Surjective y → y H ≠ 0 →
      ∀ p : Path x (geometricPoint y),
        χ (Loop.transport p (frobenius y)) = ψ (Loop.transport p (frobenius y))) :
    χ = ψ := by
  letI : IsIntegrallyClosed k[X] := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let u := geometricPoint (awayPoint H hH)
  obtain ⟨q⟩ := path_exists x (u.over k[X])
  have hq : Continuous (Loop.transport q) := by
    refine continuous_iInf_rng.mpr fun A => continuous_induced_rng.mpr ?_
    letI : TopologicalSpace (Equiv.Perm (Fiber (u.over k[X]) A)) := ⊥
    letI : DiscreteTopology (Equiv.Perm (Fiber (u.over k[X]) A)) := ⟨rfl⟩
    letI : TopologicalSpace (Fiber x A ≃ Fiber x A) := ⊥
    exact Continuous.comp (f := fun g : Loop (u.over k[X]) => g.app A)
      (g := fun e => ((q.app A).trans e).trans (q.app A).symm)
      continuous_of_discreteTopology (Loop.continuous_app _ A)
  have den := (Loop.transport q).surjective.denseRange.comp
    ((open_surjective H hH).denseRange.comp
      (chebotarev k H hH u).denseRange_val (Loop.continuous_restrict k[X] u)) hq
  apply DFunLike.coe_injective
  apply den.equalizer hc hd
  funext z
  obtain ⟨g,K,hK,hfin,y,hy,p,rfl⟩ := z
  let a := algebraMap k[X] (Localization.Away H)
  have hn : (y.comp a) H ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away H) H).map y).ne_zero
  simp only [Function.comp_apply,Loop.restrict_transport,restrict_frobenius]
  exact he K (y.comp a) (restrict_closed H y hy) hn (q.trans (p.over k[X]))

theorem trivial_on_open (H : k[X]) (hH : H ≠ 0) (x : Point k[X])
    (χ : Loop x →* B) (hc : Continuous χ)
    (he : ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K), Function.Surjective y → y H ≠ 0 →
      ∀ p : Path x (geometricPoint y), χ (Loop.transport p (frobenius y)) = 1) :
    χ = 1 :=
  detect H hH x χ 1 hc continuous_const he

omit [TopologicalSpace B] [T2Space B] in
/-- The finite coefficient argument passes to any separated system of
reductions. Only injectivity into the product and continuity of each
reduced character are needed. -/
theorem reductions_detect {ι : Type*} (C : ι → Type*) [∀ i, CommGroup (C i)]
    [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    (red : ∀ i, B →* C i) (hs : Function.Injective (fun b => fun i => red i b))
    (H : k[X]) (hH : H ≠ 0) (x : Point k[X]) (χ : Loop x →* B)
    (hc : ∀ i, Continuous ((red i).comp χ))
    (he : ∀ (K : Type) [Field K] [Finite K] (y : k[X] →+* K), Function.Surjective y → y H ≠ 0 →
      ∀ p : Path x (geometricPoint y), χ (Loop.transport p (frobenius y)) = 1) :
    χ = 1 := by
  apply MonoidHom.ext
  intro g
  apply hs
  funext i
  have hi := trivial_on_open H hH x _ (hc i) fun K _ _ y hs hy p => by
    rw [MonoidHom.comp_apply,he K y hs hy p,map_one]
  exact (DFunLike.congr_fun hi g).trans (map_one (red i)).symm

end
end GL3LLC.AffineEtale
