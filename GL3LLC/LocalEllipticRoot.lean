import GL3LLC.LocalEllipticCyclic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect

/-!
# Lifting a regular elliptic characteristic root

The reduced cubic has a root in the given cubic residue extension by
uniqueness of finite fields. The root is simple and Newton lifting works
in every truncated ring, including at the first level.
-/

namespace GL3LLC.LocalUnram.EllipticCoord
noncomputable section
open Polynomial

variable {A B k l : Type} [CommRing A] [CommRing B] [Field k] [Field l]
  [Finite k] [Finite l] [Algebra k l]

omit [Finite k] in
theorem residue_root (hf : Module.finrank k l = 3) (p : k[X])
    (hirr : Irreducible p) (hd : p.natDegree = 3) :
    ∃ y : l, (p.map (algebraMap k l)).IsRoot y := by
  letI : Fact (Irreducible p) := ⟨hirr⟩
  have h : Module.finrank k (AdjoinRoot p) = 3 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank k (AdjoinRoot p) ∣ Module.finrank k l by rw [h, hf])
  refine ⟨φ (AdjoinRoot.root p), ?_⟩
  rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self, map_zero]

omit [Finite k] [Finite l] [Algebra k l] in
theorem lift_simple (ρ : B →+* l) [IsLocalHom ρ] (hs : Function.Surjective ρ)
    (hn : ∀ x, ρ x = 0 → IsNilpotent x) (p : B[X]) (hsep : (p.map ρ).Separable)
    (y : l) (hy : (p.map ρ).IsRoot y) :
    ∃ t : B, ρ t = y ∧ p.IsRoot t := by
  obtain ⟨x, rfl⟩ := hs y
  have he : IsNilpotent (aeval x p) := by
    apply hn
    rw [coe_aeval_eq_eval, ← eval_map_apply]
    exact hy
  have hu : IsUnit (aeval x (derivative p)) := by
    apply IsUnit.of_map ρ
    rw [coe_aeval_eq_eval, ← eval_map_apply, ← derivative_map]
    obtain ⟨u,v,hu⟩ := hsep
    have h := congrArg (eval (ρ x)) hu
    simp only [eval_add, eval_mul, show eval (ρ x) (p.map ρ) = 0 from hy,
      mul_zero, zero_add, eval_one] at h
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero he hu
  rw [coe_aeval_eq_eval] at ht'
  refine ⟨t, ?_, ht'⟩
  have h := isNilpotent_iff_eq_zero.mp (ht.map ρ)
  exact (sub_eq_zero.mp ((map_sub ρ x t).symm.trans h)).symm

theorem regular_root (ρ : A →+* k) (τ : B →+* l) [IsLocalHom τ]
    (hs : Function.Surjective τ) (hn : ∀ x, τ x = 0 → IsNilpotent x)
    (i : A →+* B) (hc : τ.comp i = (algebraMap k l).comp ρ)
    (hf : Module.finrank k l = 3)
    (X : Matrix3 A) (hX : irreducibleResidue k (ρ.mapMatrix X)) :
    ∃ t : B, nonscalarResidue k l (τ t) ∧ (X.charpoly.map i).IsRoot t := by
  let p := (ρ.mapMatrix X).charpoly
  have hirr : Irreducible p := regular_irreducible hX
  have hd : p.natDegree = 3 := by simp [p, Matrix.charpoly_natDegree_eq_dim]
  obtain ⟨y, hy⟩ := residue_root hf p hirr hd
  have hm : (X.charpoly.map i).map τ = p.map (algebraMap k l) := by
    rw [Polynomial.map_map, hc, ← Polynomial.map_map]
    exact congrArg (Polynomial.map _) (X.charpoly_map ρ).symm
  have hsep : ((X.charpoly.map i).map τ).Separable := by
    rw [hm]
    exact (PerfectField.separable_of_irreducible hirr).map
  obtain ⟨t, ht, ht'⟩ := lift_simple τ hs hn (X.charpoly.map i) hsep y (hm.symm ▸ hy)
  refine ⟨t, ?_, ht'⟩
  intro a ha
  rw [IsRoot, ← ht, ha, eval_map_apply] at hy
  exact (regular_iff_rootless _).mp hX a ((map_eq_zero_iff _ (algebraMap k l).injective).mp hy)

end
end GL3LLC.LocalUnram.EllipticCoord
