import GL3LLC.FourierRayLine
import GL3LLC.FourierCycleCoordinates
import GL3LLC.FourierCyclePhase
import GL3LLC.FourierLineDet

/-!
# Frobenius on the compactly supported polynomial-phase stalk

Write u = 1/X. The extension of the source character is the rank-one
idèle character unramified on the torus, tame at infinity and prescribed
at zero. On a monic zero-cycle the two trace factors are respectively
the product over its closed points and the additive character applied
to the sum over its geometric roots with multiplicities.
-/

open LanglandsFirstMainLemma
open scoped Polynomial LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open FourierNewton LocalWeil FiniteGaloisRepresentations

noncomputable section
variable {k : Type} [Field k] [Finite k]

namespace PolynomialStalk

omit [Finite k] in
theorem poly_top (f : ℕ → k) (N : ℕ) :
    (poly f (N+1)).coeff (N+1) = f (N+1) := by
  rw [poly,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem N (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    rw [Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]

omit [Finite k] in
theorem poly_degree (f : ℕ → k) (N : ℕ) (ht : f (N+1) ≠ 0) :
    (poly f (N+1)).natDegree = N+1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [poly_top])
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Finset.mem_range.mp hi

omit [Finite k] in
theorem poly_zero (f : ℕ → k) (n : ℕ) : (poly f n).coeff 0 = 0 := by
  simp [poly]

/-- The compactly supported cohomology groups with the geometric
Frobenius on degree one. -/
structure Groups where
  H : ℕ → FGModuleCat.{0} ℂ
  Fr : H 1 ≃ₗ[ℂ] H 1

namespace Classical

/-- Compact support on the geometric torus for the specified ray class
character tensored with AS(−H). Coefficients are transported to ℂ. -/
axiom compact {k : Type} [Field k] [Finite k] (L : RayLine k)
    (Ψ : FiniteAddChar k) (H : k[X]) : Groups

/-- Swan number of the AS(−H) factor at infinity. -/
axiom asBreak {k : Type} [Field k] [Finite k] (Ψ : FiniteAddChar k) (H : k[X]) : ℕ

/-- Classical Artin–Schreier ramification for a pole of order
prime to the residue characteristic. -/
axiom asBreak_eq {k : Type} [Field k] [Finite k] (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
    (H : k[X]) (h : 0 < H.natDegree) (hp : ¬ ringChar k ∣ H.natDegree) :
    asBreak Ψ H = H.natDegree

/-- Degree zero on a connected nonproper curve and degree two by
duality for a rank-one system with nontrivial wild inertia. -/
axiom vanish {k : Type} [Field k] [Finite k] (L : RayLine k) (Ψ : FiniteAddChar k)
    (H : k[X]) (hw : 0 < asBreak Ψ H) :
    Module.finrank ℂ ((compact L Ψ H).H 0) = 0 ∧ Module.finrank ℂ ((compact L Ψ H).H 2) = 0

/-- Euler characteristic on the projective line for extension by zero
at both rational ends. The AS factor is lisse at zero and L is tame
at infinity. -/
axiom gos {k : Type} [Field k] [Finite k] (L : RayLine k) (Ψ : FiniteAddChar k)
    (H : k[X]) (χ : LocalQuasiCharData k⸨X⸩) (hχ : L.origin = χ.character) :
    let A := compact L Ψ H
    (Module.finrank ℂ (A.H 0) : ℤ) - Module.finrank ℂ (A.H 1) + Module.finrank ℂ (A.H 2) =
      2 - (1 + ((χ.conductor - 1 : ℕ) : ℤ)) - (1 + (asBreak Ψ H : ℤ))

/-- Grothendieck's Euler product on the torus, in degree d. Each
effective divisor is a monic polynomial with nonzero constant term.
The hypothesis on w states the additive trace on the divisor. -/
axiom euler {k : Type} [Field k] [Finite k] (L : RayLine k) (Ψ : FiniteAddChar k)
    (H : k[X]) (h₀ : Module.finrank ℂ ((compact L Ψ H).H 0) = 0)
    (h₂ : Module.finrank ℂ ((compact L Ψ H).H 2) = 0)
    (d : ℕ) [Fintype (MonicCycle k d)] (w : MonicCycle k d → k)
    (hw : ∀ Q, ((Q.val.aroots (AlgebraicClosure k)).map
      (fun u => Polynomial.aeval u H)).sum = algebraMap k (AlgebraicClosure k) (w Q)) :
    let A := compact L Ψ H
    (Polynomial.reflect (Module.finrank ℂ (A.H 1)) A.Fr.toLinearMap.charpoly).coeff d =
      ∑ Q : MonicCycle k d, (L.trace Q.val : ℂ) * Ψ (-(w Q))

end Classical

open Classical

variable (χ : LocalQuasiCharData k⸨X⸩) (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)

abbrev stalk (H : k[X]) := compact (RayLine.extend χ.character) Ψ H

def Q (H : k[X]) : ℂ := LinearMap.det (stalk χ Ψ H).Fr.toLinearMap

theorem Q_ne_zero (H : k[X]) : Q χ Ψ H ≠ 0 := by
  simpa only [LinearEquiv.coe_det,Q] using (LinearEquiv.det (stalk χ Ψ H).Fr).ne_zero

include hΨ in
theorem dimension (H : k[X]) (h : 0 < H.natDegree) (hp : ¬ ringChar k ∣ H.natDegree) :
    let A := stalk χ Ψ H
    Module.finrank ℂ (A.H 0) = 0 ∧ Module.finrank ℂ (A.H 2) = 0 ∧
      Module.finrank ℂ (A.H 1) = χ.conductor - 1 + H.natDegree := by
  have hr := asBreak_eq Ψ hΨ H h hp
  obtain ⟨h₀,h₂⟩ := vanish (RayLine.extend χ.character) Ψ H (by omega)
  have he := gos (RayLine.extend χ.character) Ψ H χ rfl
  dsimp only at he
  rw [h₀,h₂,hr] at he
  exact ⟨h₀,h₂,by dsimp only [stalk]; omega⟩

variable [Fintype k] [DecidableEq k]

include hΨ in
/-- The coefficient of highest possible degree in the Euler product
is the sum over all the coefficient tuples, with no ordering of roots. -/
theorem determinant_sum (f : ℕ → k) (N : ℕ)
    (ht : f (N+1) ≠ 0) (hp : ¬ ringChar k ∣ N+1) :
    Q χ Ψ (poly f (N+1)) =
      (-1 : ℂ) ^ (χ.conductor-1+N+1) * traceSum χ Ψ (χ.conductor-1) N f := by
  let m := χ.conductor-1+N
  let H := poly f (N+1)
  have hd : H.natDegree = N+1 := poly_degree f N ht
  obtain ⟨h₀,h₂,hr⟩ := dimension χ Ψ hΨ H (by omega) (by rwa [hd])
  have hdim : Module.finrank ℂ ((stalk χ Ψ H).H 1) = m+1 := by rw [hr,hd]; omega
  let e := cycleEquiv k m
  letI : Fintype (MonicCycle k (m+1)) := Fintype.ofEquiv _ e
  let w : MonicCycle k (m+1) → k :=
    fun R => phase f (normalized m (e.symm R).1 (e.symm R).2) (N+1)
  have hw (R : MonicCycle k (m+1)) :
      ((R.val.aroots (AlgebraicClosure k)).map
        (fun u => Polynomial.aeval u H)).sum = algebraMap k (AlgebraicClosure k) (w R) := by
    obtain ⟨⟨p,a⟩,rfl⟩ := e.surjective R
    simp only [w,Equiv.symm_apply_apply]
    exact sum_roots_phase m p a _ (e (p,a)).property.1 (e (p,a)).property.2.1
      (cycleEquiv_coeff m p a) f (N+1) (by omega)
  have he := Classical.euler (RayLine.extend χ.character) Ψ H h₀ h₂ (m+1) w hw
  change (Polynomial.reflect (Module.finrank ℂ ((stalk χ Ψ H).H 1))
    (stalk χ Ψ H).Fr.toLinearMap.charpoly).coeff (m+1) = _ at he
  rw [hdim,Polynomial.coeff_reflect,Polynomial.revAt_le le_rfl,Nat.sub_self,
    ← Equiv.sum_comp e] at he
  change LinearMap.det (stalk χ Ψ H).Fr.toLinearMap = _
  rw [LinearMap.det_eq_sign_charpoly_coeff, hdim, he, traceSum]
  apply congrArg (fun z => (-1 : ℂ) ^ (m+1) * z)
  apply Finset.sum_congr rfl
  rintro ⟨p,a⟩ _
  simp only [w,Equiv.symm_apply_apply,cycleTrace_eq_criticalProduct]
  rfl

omit [Finite k] [Fintype k] [DecidableEq k] in
theorem linear_phase : poly (fun _ => (1 : k)) 1 = Polynomial.X := by simp [poly]

include hΨ in
theorem linear :
    Q χ Ψ Polynomial.X = (-1 : ℂ) ^ (χ.conductor-1+1) *
      numerical k⸨X⸩ (lineRep (lift _ χ.character)) (psiDt k Ψ hΨ) (atParameter k) := by
  have hp : ¬ ringChar k ∣ 1 := by
    intro h
    have h0 := (CharP.cast_eq_zero_iff k (ringChar k) 1).mpr h
    simp at h0
  rw [← linear_phase,determinant_sum χ Ψ hΨ (fun _ => 1) 0 one_ne_zero hp,Nat.add_zero,
    linear_numerical χ Ψ hΨ (atParameter k) (atParameter_rec k)]

include hΨ in
theorem polynomial (N : ℕ) (f : ℕ → k) (b : kˣ)
    (hb : (b:k) = ((N+1:ℕ):k) * f (N+1)) :
    Q χ Ψ (poly f (N+1)) = (-1 : ℂ)^N * G N f Ψ *
      (χ.character (constantUnit k b * parameterUnit k ^ N) : ℂ) * Q χ Ψ Polynomial.X := by
  have ht : f (N+1) ≠ 0 := right_ne_zero_of_mul (hb ▸ b.ne_zero)
  have hp : ¬ ringChar k ∣ N+1 :=
    fun h => left_ne_zero_of_mul (hb ▸ b.ne_zero)
      ((CharP.cast_eq_zero_iff k (ringChar k) (N+1)).mpr h)
  have ho : ¬ ringChar k ∣ 1 := by
    intro h
    have h0 := (CharP.cast_eq_zero_iff k (ringChar k) 1).mpr h
    simp at h0
  have hl := determinant_sum χ Ψ hΨ (fun _ => 1) 0 one_ne_zero ho
  rw [linear_phase,Nat.add_zero] at hl
  rw [determinant_sum χ Ψ hΨ f N ht hp, hl,
    traceSum_polynomial _ _ _ N (by omega) _ b hb,
    show χ.conductor - 1 + N + 1 = N + (χ.conductor - 1 + 1) by omega,_root_.pow_add]
  ring

include hΨ in
/-- Ratio on the actual compactly supported stalks. Nonvanishing of the
common scalar follows also from invertibility of geometric Frobenius. -/
theorem ratio (η : LocalQuasiCharData k⸨X⸩) (N : ℕ) (f : ℕ → k) (b : kˣ)
    (hb : (b:k) = ((N+1:ℕ):k) * f (N+1)) :
    Q χ Ψ (poly f (N+1)) / Q η Ψ (poly f (N+1)) =
      ((χ.character / η.character) (constantUnit k b * parameterUnit k ^ N) : ℂ) *
        (Q χ Ψ Polynomial.X / Q η Ψ Polynomial.X) := by
  have h := Q_ne_zero χ Ψ (poly f (N+1))
  rw [polynomial χ Ψ hΨ N f b hb] at h
  have hc : (-1:ℂ)^N * G N f Ψ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hdiv (v : k⸨X⸩ˣ) : ((χ.character / η.character) v : ℂ) =
      (χ.character v:ℂ) / (η.character v:ℂ) := Units.val_div_eq_div_val _ _
  rw [polynomial χ Ψ hΨ N f b hb,polynomial η Ψ hΨ N f b hb,
    mul_assoc (_ * _),mul_assoc ((-1:ℂ)^N * G N f Ψ),mul_div_mul_left _ _ hc,
    ← div_mul_div_comm,hdiv]

end PolynomialStalk
end
end GL3LLC.Fourier
