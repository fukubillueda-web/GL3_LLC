import GL3LLC.WittReciprocity
import GL3LLC.WittGhostEstimate
import GL3LLC.LaurentWittLift
import GL3LLC.LaurentArtinSchreier

/-!
# Explicit reciprocity and the quadratic unit range

Use integral Laurent series over the unramified Witt ring. We need
only the case of the ghost formula where the residue belongs to the
last layer 3^n W(k) modulo 3^(n+1). The hypotheses of that formula
are verified below for an arbitrary last coordinate, and separately
for the quadratic exponential in the full range 3r > N.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.WittPolar

open Fourier WittLift HahnSeries ResidualCharThree CubicResidueData

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- Abbes–Saito, Local Fourier transform and epsilon factors, Compos.
Math. 146 (2010), proof of Proposition 8.11, equation (8.11.3) and
the reduction of the trace on the last layer on pp. 1541–42.
https://doi.org/10.1112/S0010437X09004631

The integral lifts belong to W(k)((u)), inside its 3-adic completion.
Their images modulo 3^(n+1) are the lifts used in (8.11.3). For a
residue equal to 3^n times that of Z, its trace modulo 3^(n+1) is
3^n times the finite-field trace of the reduction of Res Z. The
minus sign in geometric reciprocity cancels the inverse exponential
in the definition of IsCharacter. -/
axiom ghost_residue (a : Vector k n) (χ : ContinuousQuasiChar k⸨X⸩) (hχ : IsCharacter a χ)
    (A : Fin (n+1) → (WittVector 3 k)⸨X⸩) (hA : ∀ i, red k (A i) = a.coeff i)
    (u : k⸨X⸩ˣ) (X Y Z : (WittVector 3 k)⸨X⸩)
    (hx : red k X = (u : k⸨X⸩)) (hy : X*Y = 1)
    (hz : (ghost A * WittLift.derivation (WittVector 3 k) X * Y).coeff (-1) =
      ((3:(WittVector 3 k)⸨X⸩)^n * Z).coeff (-1)) :
    χ u = absoluteTraceAddCharThreeUnits k standardPsi0 ((red k Z).coeff (-1))

omit [Finite k] [CharP k 3] in
theorem ghost_last (n : ℕ) (x : k⸨X⸩) :
    ghost (fun i => WittLift.lift ((last n x).coeff i)) =
      3^n * WittLift.lift x := by
  unfold ghost
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro i _ h
    dsimp only
    rw [last_coeff_of_ne _ _ _ h, lift_zero,zero_pow (by positivity),mul_zero]
  · simp

/-- The n-fold Verschiebung of the length-one vector gives exactly
the Artin–Schreier character with the positive trace exponential. -/
theorem character_last (n : ℕ) (f : k⸨X⸩) : character (last n f) = asChar k f := by
  apply ContinuousMonoidHom.ext
  intro u
  obtain ⟨X,Y,hx,hy⟩ := exists_unit_lift u
  let Z := WittLift.lift f * WittLift.derivation (WittVector 3 k) X * Y
  have hh : red k Y = (u : k⸨X⸩)⁻¹ := by
    have he := congrArg (red k) hy
    rw [map_mul,hx,map_one] at he
    exact eq_inv_of_mul_eq_one_right he
  rw [ghost_residue _ _ (character_spec _) (fun i => WittLift.lift ((last n f).coeff i))
    (fun _ => red_lift _) u X Y Z hx hy (by rw [ghost_last]; unfold Z; simp [mul_assoc]),
    asChar_residue]
  unfold Z
  rw [map_mul,map_mul,red_lift,red_derivation,hx,hh,WittLift.derivation_apply,← div_eq_mul_inv]
  rfl

omit [Finite k] in
private theorem exists_half (k : Type) [Field k] [CharP k 3] :
    ∃ H : (WittVector 3 k)⸨X⸩, 2 * H = 1 ∧ From 0 H := by
  have h2 : (2:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)
  have hu : IsUnit (2 : WittVector 3 k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (2 : WittVector 3 k) ≠ 0
    rw [map_ofNat]
    exact h2
  obtain ⟨h,he⟩ := hu.exists_right_inv
  refine ⟨HahnSeries.C h, ?_, from_constant h⟩
  simpa only [map_mul,map_ofNat,map_one] using congrArg (HahnSeries.C (Γ := ℤ)) he

omit [Finite k] [CharP k 3] in
private theorem red_differential (a : Vector k n) :
    red k (∑ i, (WittLift.lift (a.coeff i))^(3^(n-i.val)-1) *
      WittLift.derivation (WittVector 3 k) (WittLift.lift (a.coeff i))) = D a := by
  rw [D_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,red_derivation,red_lift]
  rfl

/-- The level N need not be minimal and the Witt representative need
not be polar. In particular this applies after changing the last entry. -/
theorem character_exp2 (a : Vector k n) (N : ℕ) (ha : Fil N a)
    (r : ℕ) (hr : N < 3*r) (x : k⸨X⸩) (hx : x ∈ lattice k⸨X⸩ r)
    (u : k⸨X⸩ˣ) (hu : (u : k⸨X⸩) = 1+x+x^2/2) :
    character a u = (laurentPsi k).character (-(single 1 1 * D a * x)) := by
  let X := WittLift.lift x
  let A := fun i => WittLift.lift (a.coeff i)
  let δ := WittLift.derivation (WittVector 3 k)
  let B := ∑ i : Fin (n+1), A i ^ (3^(n-i.val)-1) * δ (A i)
  obtain ⟨H,hH,hH0⟩ := exists_half k
  have hX : From (r:ℤ) X := fun i hi =>
    (lift_coeff_zero x i).mpr (coeff_zero_of_mem_lattice k hx hi)
  have hd : From ((r:ℤ)-1) (δ X) := by
    intro i hi
    rw [show δ X = WittLift.derivation (WittVector 3 k) X from rfl, derivation_coeff,
        hX (i+1) (by omega),mul_zero]
  have hd2 : From 1 (X+H*X^2) :=
    (hX.mono (by omega)).add ((hH0.mul (hX.pow 2)).mono (by norm_num; omega))
  obtain ⟨Y,hY,hY0⟩ := exists_inverse _ hd2
  rw [← add_assoc] at hY
  have hg : From (-(N:ℤ)) (ghost A) := by
    apply ghost_from
    intro i
    simpa only [A,lift_order] using ha i
  have hres := residue_exp2 δ deriv_residue_zero N r (by omega) (ghost A) X H Y
    hg hX hd hH hH0 hY hY0
  have hred : red k (1+X+H*X^2) = (u : k⸨X⸩) := by
    have hhalf := congrArg (red k) hH
    rw [map_mul,map_ofNat,map_one] at hhalf
    rw [hu,map_add,map_add,map_one,map_mul,map_pow,show red k X = x from red_lift _,
      div_eq_mul_inv,eq_inv_of_mul_eq_one_right hhalf,mul_comm]
  have hZ : (ghost A * δ (1+X+H*X^2) * Y).coeff (-1) =
      ((3:(WittVector 3 k)⸨X⸩)^n * (-(X*B))).coeff (-1) := by
    rw [hres,show δ (ghost A) = 3^n*B from ghost_deriv δ A]
    ring_nf
  rw [ghost_residue _ _ (character_spec a) A (fun _ => red_lift _) u _ _ _ hred hY hZ,
    map_neg, map_mul, show red k B = D a from red_differential a,
    show red k X = x from red_lift _,laurentPsi_units]
  rw [mul_assoc (single 1 1), coeff_neg, coeff_neg, coeff_single_mul, zero_sub,
    one_mul, mul_comm x]

end
end GL3LLC.WittPolar
