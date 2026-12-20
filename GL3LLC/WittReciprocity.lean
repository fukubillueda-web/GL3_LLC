import GL3LLC.ClassicalWeilReciprocity
import GL3LLC.WittLast
import GL3LLC.LaurentResidueCharacter

/-!
# Artin–Schreier–Witt characters and geometric reciprocity

We use length n+1. Solutions and reciprocity lifts are actual Witt
vectors over the algebraic closure and elements of the local Weil
group. A natural representative of any displacement can be used
in the exponential. In particular there is no choice of embedding
of the group of complex roots of unity left implicit.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open LocalWeil

noncomputable section

section Map

variable {R S : Type} [CommRing R] [CommRing S]
  (d : ℕ) (f : R →+* S)

private def mapped (x : TruncatedWittVector 3 d R) : TruncatedWittVector 3 d S :=
  TruncatedWittVector.mk 3 fun i => f (x.coeff i)

private theorem mapped_truncate (x : WittVector 3 R) :
    mapped d f (WittVector.truncate d x) = WittVector.truncate d (WittVector.map f x) := by
  ext1 i
  simp [mapped, WittVector.map_coeff]

def mapW : TruncatedWittVector 3 d R →+* TruncatedWittVector 3 d S where
  toFun := mapped d f
  map_zero' := by
    simpa only [map_zero] using mapped_truncate d f 0
  map_one' := by
    simpa only [map_one] using mapped_truncate d f 1
  map_add' x y := by
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective 3 d R x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective 3 d R y
    rw [← map_add, mapped_truncate, map_add, map_add, mapped_truncate, mapped_truncate]
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := WittVector.truncate_surjective 3 d R x
    obtain ⟨y,rfl⟩ := WittVector.truncate_surjective 3 d R y
    rw [← map_mul, mapped_truncate, map_mul, map_mul, mapped_truncate, mapped_truncate]

@[simp] theorem mapW_coeff (x : TruncatedWittVector 3 d R) (i : Fin d) :
    (mapW d f x).coeff i = f (x.coeff i) := rfl

theorem mapW_truncate {m : ℕ} (h : d ≤ m) (x : TruncatedWittVector 3 m R) :
    mapW d f (TruncatedWittVector.truncate h x) =
      TruncatedWittVector.truncate h (mapW m f x) := by
  ext1 i
  simp only [mapW_coeff,TruncatedWittVector.coeff_truncate]

end Map

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

abbrev Geometric (k : Type) [Field k] (n : ℕ) :=
  TruncatedWittVector 3 (n+1) (AlgebraicClosure k⸨X⸩)

def Root (a : Vector k n) (y : Geometric k n) : Prop :=
  mapW (n+1) (frobenius (AlgebraicClosure k⸨X⸩) 3) y - y =
    mapW (n+1) (algebraMap _ _) a

def Displacement (g : W k⸨X⸩) (y : Geometric k n) (z : ℕ) : Prop :=
  mapW (n+1) (g.val.toRingEquiv.toRingHom) y - y = z

def phase (n z : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * z) / 3^(n+1))

def IsCharacter (a : Vector k n) (χ : ContinuousQuasiChar k⸨X⸩) : Prop :=
  (∃ y, Root a y) ∧
  ∀ y, Root a y → ∀ g : W k⸨X⸩, (∃ z, Displacement g y z) ∧
    ∀ z, Displacement g y z → (χ (recMap _ g) : ℂ) = phase n z

/-- Artin–Schreier–Witt exact sequence and its local reciprocity
pairing. Abbes–Saito, Local Fourier transform and epsilon factors,
Compos. Math. 146 (2010), §2.5 (2.5.1–2), pp. 1512–13, and proof
of Proposition 8.11, pp. 1540–41, definition immediately before
(8.11.3). The negative complex exponential is the inverse of the
standard character, paired with geometric reciprocity.
https://doi.org/10.1112/S0010437X09004631 -/
axiom artinSchreierWitt (a : Vector k n) :
    ∃ χ : ContinuousQuasiChar k⸨X⸩, IsCharacter a χ

def character (a : Vector k n) : ContinuousQuasiChar k⸨X⸩ :=
  (artinSchreierWitt a).choose

theorem character_spec (a : Vector k n) : IsCharacter a (character a) :=
  (artinSchreierWitt a).choose_spec

theorem IsCharacter.unique {a : Vector k n} {χ : ContinuousQuasiChar k⸨X⸩}
    (h : IsCharacter a χ) : χ = character a := by
  obtain ⟨y,hy⟩ := h.1
  ext x
  obtain ⟨g,rfl⟩ := (reciprocity _).1 x
  obtain ⟨z,hz⟩ := (h.2 y hy g).1
  exact ((h.2 y hy g).2 z hz).trans (((character_spec a).2 y hy g).2 z hz).symm

theorem character_add (a b : Vector k n) : character (a+b) = character a * character b := by
  obtain ⟨y,hy⟩ := (character_spec a).1
  obtain ⟨w,hw⟩ := (character_spec b).1
  have ha : Root (a+b) (y+w) := by
    unfold Root at *
    rw [map_add, map_add, ← hy, ← hw]
    abel
  ext x
  obtain ⟨g,rfl⟩ := (reciprocity _).1 x
  obtain ⟨z,hz⟩ := ((character_spec a).2 y hy g).1
  obtain ⟨t,ht⟩ := ((character_spec b).2 w hw g).1
  have hd : Displacement g (y+w) (z+t) := by
    unfold Displacement at *
    rw [map_add, Nat.cast_add, ← hz, ← ht]
    abel
  rw [((character_spec _).2 _ ha _).2 _ hd,ContinuousMonoidHom.mul_apply, Units.val_mul,
    ((character_spec _).2 _ hy _).2 _ hz, ((character_spec _).2 _ hw _).2 _ ht]
  simp only [phase, Nat.cast_add, ← Complex.exp_add]
  congr 1
  ring

@[simp] theorem character_zero : character (0 : Vector k n) = 1 :=
  by
  apply ContinuousMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun (character_add (0 : Vector k n) 0) x
  rw [zero_add,ContinuousMonoidHom.mul_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

@[simp] theorem character_neg (a : Vector k n) : character (-a) = (character a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← character_add, neg_add_cancel, character_zero]

theorem character_sub (a b : Vector k n) : character (a-b) = character a * (character b)⁻¹ := by
  rw [sub_eq_add_neg, character_add, character_neg]

theorem character_truncate (a : Vector k n) {i : ℕ} (h : i ≤ n) :
    character (TruncatedWittVector.truncate (Nat.succ_le_succ h) a) =
      character a ^ (3^(n-i) : ℕ) := by
  obtain ⟨y,hy⟩ := (character_spec a).1
  let t := TruncatedWittVector.truncate (p := 3) (R := AlgebraicClosure k⸨X⸩)
    (Nat.succ_le_succ h)
  have ht : Root (TruncatedWittVector.truncate (Nat.succ_le_succ h) a) (t y) := by
    unfold Root at *
    unfold t
    rw [mapW_truncate, ← map_sub, hy, mapW_truncate]
  ext x
  obtain ⟨g,rfl⟩ := (reciprocity _).1 x
  obtain ⟨z,hz⟩ := ((character_spec a).2 y hy g).1
  have hd : Displacement g (t y) z := by
    unfold Displacement at *
    unfold t
    rw [mapW_truncate, ← map_sub, hz, map_natCast]
  rw [((character_spec _).2 _ ht _).2 _ hd,ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val,
    ((character_spec _).2 _ hy _).2 _ hz]
  unfold phase
  rw [← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat,
    show n+1 = (n-i)+(i+1) by omega, pow_add (3:ℂ) (n-i)]
  congr 1
  field_simp

theorem character_coboundary (a : Vector k n) :
    character (mapW _ (frobenius k⸨X⸩ 3) a - a) = 1 := by
  let y : Geometric k n := mapW _ (algebraMap _ _) a
  have hy : Root (mapW _ (frobenius k⸨X⸩ 3) a - a) y := by
    unfold Root y
    rw [map_sub]
    congr 1
    ext1 i
    simp [frobenius_def]
  ext x
  obtain ⟨g,rfl⟩ := (reciprocity _).1 x
  have hd : Displacement g y 0 := by
    unfold Displacement y
    rw [Nat.cast_zero, sub_eq_zero]
    ext1 i
    simp only [mapW_coeff]
    exact g.val.commutes _
  rw [((character_spec _).2 _ hy _).2 _ hd]
  simp [phase]

theorem character_add_coboundary (a b : Vector k n) :
    character (a + (mapW _ (frobenius k⸨X⸩ 3) b - b)) = character a := by
  rw [character_add, character_coboundary]
  ext x
  simp

end
end GL3LLC.WittPolar
