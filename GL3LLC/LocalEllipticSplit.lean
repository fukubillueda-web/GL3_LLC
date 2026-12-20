import GL3LLC.LocalEllipticRoot
import GL3LLC.LocalSkewFrame

/-!
# Characteristic polynomials and centralizers in cubic splitting coordinates
-/

namespace GL3LLC.LocalUnram.EllipticCoord
noncomputable section
open Polynomial Matrix Skew

variable {A B k l : Type} [CommRing A] [CommRing B] [Field k] [Field l] [Algebra k l]
  (D : Frame A B)

theorem charpoly_conj (g : (Matrix3 A)ˣ) (X : Matrix3 A) :
    (g.val * X * g.inv).charpoly = X.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_val, one_mul]

theorem charpoly_mult (t : B) :
    (D.mult t).charpoly.map D.i =
      (X - C t) * ((X - C (D.σ t)) * (X - C (D.σ (D.σ t)))) := by
  have hd : Skew.diag D.σ t = Matrix.diagonal ![t, D.σ t, D.σ (D.σ t)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Skew.diag]
  rw [← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, ← charpoly_conj D.V,
    ← D.split_eq, D.split_mult, hd, Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_succ]

theorem sigma_root (p : A[X]) (t : B) (h : (p.map D.i).IsRoot t) :
    (p.map D.i).IsRoot (D.σ t) := by
  have hc : D.σ.toRingHom.comp D.i = D.i := RingHom.ext D.fixed
  have he := eval_map_apply (p := p.map D.i) D.σ.toRingHom t
  rw [Polynomial.map_map, hc, show eval t (p.map D.i) = 0 from h, map_zero] at he
  exact he

theorem root_charpoly [Nontrivial A] [Nontrivial B] (Y : Matrix3 A) (t : B)
    (hu : IsUnit (D.σ t - t)) (ht : (Y.charpoly.map D.i).IsRoot t) :
    Y.charpoly = (D.mult t).charpoly := by
  have hv : IsUnit (D.σ (D.σ t) - D.σ t) := by simpa only [map_sub] using hu.map D.σ
  have hw : IsUnit (t - D.σ (D.σ t)) := by simpa only [map_sub, D.cube] using hv.map D.σ
  have ht' := sigma_root D Y.charpoly _ ht
  have ht'' := sigma_root D Y.charpoly _ ht'
  apply Polynomial.map_injective D.i D.inj
  rw [charpoly_mult]
  let m := fun x : B => monic_X_sub_C x
  apply eq_of_monic_of_dvd_of_natDegree_le ((m _).mul ((m _).mul (m _)))
    (Y.charpoly_monic.map D.i)
  · have h₁ := (isCoprime_X_sub_C_of_isUnit_sub hu).symm
    have h₂ := (isCoprime_X_sub_C_of_isUnit_sub hv).symm
    have h₃ := isCoprime_X_sub_C_of_isUnit_sub hw
    exact (h₁.mul_right h₃).mul_dvd (dvd_iff_isRoot.mpr ht)
      (h₂.mul_dvd (dvd_iff_isRoot.mpr ht') (dvd_iff_isRoot.mpr ht''))
  · rw [Y.charpoly_monic.natDegree_map, Matrix.charpoly_natDegree_eq_dim,
      (m _).natDegree_mul ((m _).mul (m _)), (m _).natDegree_mul (m _)]
    simp

theorem centralizer (t : Bˣ) (hu : IsUnit (D.σ t - t.val)) (g : (Matrix3 A)ˣ)
    (h : g * D.embed t = D.embed t * g) : ∃ b, D.embed b = g := by
  have hv : IsUnit (D.σ (D.σ t) - D.σ t) := by simpa only [map_sub] using hu.map D.σ
  have hw : IsUnit (t.val - D.σ (D.σ t)) := by simpa only [map_sub,D.cube] using hv.map D.σ
  have he := congrArg (fun x : (Matrix3 A)ˣ => D.split x.val) h
  simp only [Units.val_mul, map_mul, D.split_embed] at he
  have h₁ := congrArg (fun Y : Matrix3 B => Y 0 1) he
  have h₂ := congrArg (fun Y : Matrix3 B => Y 0 2) he
  simp [Skew.diag, Matrix.mul_apply, Fin.sum_univ_succ] at h₁ h₂
  have hz₁ : D.split g.val 0 1 = 0 := hu.mul_left_eq_zero.mp (by
    rw [mul_sub, h₁, mul_comm, sub_self])
  have hz₂ : D.split g.val 0 2 = 0 := hw.mul_left_eq_zero.mp (by
    rw [mul_sub, h₂, mul_comm, sub_self])
  have he' := D.decompose g.val
  rw [hz₁, hz₂, map_zero, zero_mul, zero_mul, add_zero, add_zero] at he'
  exact ⟨(D.mult_unit _ (he' ▸ g.isUnit :
    IsUnit (D.mult (D.split g.val 0 0)))).unit, Units.ext he'.symm⟩

theorem conj_spectrum (τ : B →+* l) [IsLocalHom τ] (t u : Bˣ)
    (h : IsConj (D.embed t) (D.embed u)) :
    u.val = t.val ∨ u.val = D.σ t ∨ u.val = D.σ (D.σ t) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have he := congrArg (fun x : (Matrix3 A)ˣ => D.split x.val)
    (show g * D.embed t = D.embed u * g from by rw [← hg, mul_assoc, inv_mul_cancel, mul_one])
  simp only [Units.val_mul, map_mul, D.split_embed] at he
  have hz : ∃ j, IsUnit (D.split g.val 0 j) := by
    by_contra! hn
    have h0 (j : Fin 3) : τ (D.split g.val 0 j) = 0 :=
      Classical.byContradiction fun h => hn j (IsUnit.of_map τ _ (isUnit_iff_ne_zero.mpr h))
    have h1 : D.split g.val * D.split g.inv = 1 := by rw [← map_mul, g.val_inv, map_one]
    have h2 := congrArg (fun Y : Matrix3 B => τ (Y 0 0)) h1
    simp [Matrix.mul_apply, h0] at h2
  obtain ⟨j,hj⟩ := hz
  have h' := congrArg (fun Y : Matrix3 B => Y 0 j) he
  fin_cases j
  · left
    apply hj.mul_left_cancel
    simpa [Skew.diag, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using h'.symm
  · right; left
    apply hj.mul_left_cancel
    simpa [Skew.diag, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using h'.symm
  · right; right
    apply hj.mul_left_cancel
    simpa [Skew.diag, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using h'.symm

theorem conjugate_regular (ρ : A →+* k) {g h : (Matrix3 A)ˣ}
    (hh : IsConj g h) (hg : irreducibleResidue k (ρ.mapMatrix g.val)) :
    irreducibleResidue k (ρ.mapMatrix h.val) := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hh
  rw [regular_iff_rootless, RingHom.mapMatrix_apply, Matrix.charpoly_map,
    Units.val_mul, Units.val_mul]
  change ∀ b, ¬ ((a.val * g.val * a.inv).charpoly.map ρ).IsRoot b
  rw [charpoly_conj, ← Matrix.charpoly_map]
  exact (regular_iff_rootless _).mp hg

theorem regular_of_torus (ρ : A →+* k) (hs : Function.Surjective ρ)
    (τ : B →+* l) [IsLocalHom τ] (hc : τ.comp D.i = (algebraMap k l).comp ρ)
    (t : B) (ht : nonscalarResidue k l (τ t)) :
    irreducibleResidue k (ρ.mapMatrix (D.mult t)) := by
  rw [regular_iff_rootless, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  intro a ha
  obtain ⟨b, rfl⟩ := hs a
  have h0 := congrArg (algebraMap k l) ha
  change algebraMap k l (eval (ρ b) ((D.mult t).charpoly.map ρ)) = algebraMap k l 0 at h0
  rw [eval_map_apply, ← RingHom.comp_apply, ← hc, RingHom.comp_apply, map_zero,
    ← eval_map_apply, charpoly_mult] at h0
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h0
  have hu : IsUnit (D.i b - t) := by
    apply IsUnit.of_map τ
    rw [map_sub, ← RingHom.comp_apply, hc, RingHom.comp_apply]
    exact (sub_ne_zero.mpr (ht _).symm).isUnit
  have hv : IsUnit (D.i b - D.σ t) := by simpa only [map_sub, D.fixed] using hu.map D.σ
  have hw : IsUnit (D.i b - D.σ (D.σ t)) := by simpa only [map_sub, D.fixed] using hv.map D.σ
  exact ((hu.mul (hv.mul hw)).map τ).ne_zero h0

theorem conj_sigma [Nontrivial A] (ρ : A →+* k) [IsLocalHom ρ] (t u : Bˣ)
    (hr : irreducibleResidue k (ρ.mapMatrix (D.embed t).val))
    (he : u.val = D.σ t) : IsConj (D.embed t) (D.embed u) := by
  apply isConj_iff.mpr
  apply conjugate_of_charpoly ρ hr
  apply Polynomial.map_injective D.i D.inj
  change (D.mult t).charpoly.map D.i = (D.mult u).charpoly.map D.i
  rw [charpoly_mult, charpoly_mult, he, D.cube]
  ac_rfl

theorem regular_conjugate [Nontrivial A] [Nontrivial B] [Finite k] [Finite l]
    (ρ : A →+* k) [IsLocalHom ρ] (τ : B →+* l) [IsLocalHom τ]
    (hs : Function.Surjective τ) (hn : ∀ x, τ x = 0 → IsNilpotent x)
    (hc : τ.comp D.i = (algebraMap k l).comp ρ) (hf : Module.finrank k l = 3)
    (hm : ∀ t : B, nonscalarResidue k l (τ t) → IsUnit (D.σ t - t))
    (g : (Matrix3 A)ˣ) (hg : irreducibleResidue k (ρ.mapMatrix g.val)) :
    ∃ t : Bˣ, nonscalarResidue k l (τ t) ∧ IsConj (D.embed t) g := by
  obtain ⟨t, ht, hr⟩ := regular_root ρ τ hs hn D.i hc hf _ hg
  have hu : IsUnit t := IsUnit.of_map τ _ (isUnit_iff_ne_zero.mpr
    (by simpa only [map_zero] using ht 0))
  exact ⟨hu.unit, ht, (isConj_iff.mpr
    (conjugate_of_charpoly ρ hg (Y := D.embed hu.unit)
      (root_charpoly D _ _ (hm _ ht) hr))).symm⟩

end
end GL3LLC.LocalUnram.EllipticCoord
