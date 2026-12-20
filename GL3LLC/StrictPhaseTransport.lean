import GL3LLC.StrictCoordinates

/-!
# Transporting the quadratic phase under a change of parameter

In the common matrix order only the two linear correction terms survive.
The change of the square has depth at least `m+j`, and all discarded
traces therefore lie in the maximal ideal of the base field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers
open IwahoriTraceDual StrictMatrixUniformizer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A D : CubicParameter F m)

private theorem trace_quadratic (T : A.E →ₐ[F] Mat F)
    (hT : ∀ z, (T z).trace = Algebra.trace F A.E z) (x : A.E) :
    Algebra.trace F A.E (A.β * (x - x ^ 2 / 2)) =
      (T A.β * T x).trace - (T A.β * T x ^ 2).trace / 2 := by
  have hhalf : A.β * (x ^ 2 / 2) = (2 : F)⁻¹ • (A.β * x ^ 2) := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat, div_eq_mul_inv]
    ring
  rw [mul_sub, hhalf, map_sub, map_smul, smul_eq_mul, ← map_mul, hT, ← map_pow, ← map_mul,
    hT, div_eq_mul_inv, mul_comm (2 : F)⁻¹]

private theorem trace_embedAt_eq (g : Group3 F) (x : A.E) :
    (A.embedAt g x).trace = Algebra.trace F A.E x := by
  rw [embedAt_apply, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, trace_emb]

/-- The strict change of quadratic phase contributes the parameter increment
paired with the old variable and the old parameter paired with the variable increment. -/
theorem strict_phase_transport (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hchar : residueCharacteristic F = 3) (g : Group3 F) (hAD : A.SameAt D g)
    (j : ℕ) (hj : 0 < j) (hjm : j ≤ m / 2)
    (Z : Mat F) (hZ : InIwahoriPower F (-(j : ℤ)) Z)
    (he : D.embedAt g D.β = A.matrix + Z)
    (x : D.E) (y : A.E) (hx : x ∈ lattice D.E (j : ℤ)) (hy : y ∈ lattice A.E (j : ℤ))
    (hclose : InIwahoriPower F (m : ℤ) (D.embedAt g x - A.embed y)) :
    ψ.character (Algebra.trace F D.E (D.β * (x - x ^ 2 / 2))) =
      ψ.character (Algebra.trace F A.E (A.β * (y - y ^ 2 / 2))) *
      ψ.character (Z * A.embed y).trace *
      ψ.character (A.matrix * (D.embedAt g x - A.embed y)).trace := by
  let X := D.embedAt g x
  let Y := A.embed y
  let B := A.matrix
  have hX : InIwahoriPower F j X := (hAD.layer _ x).mpr hx
  have hY : InIwahoriPower F j Y := (A.layer _ y).mpr hy
  have hB : InIwahoriPower F (-(m : ℤ)) B :=
    (A.layer _ A.β).mpr ((mem_lattice A.E).mpr A.order.ge)
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have hsq := pow_sub_mem F j ((m : ℤ) - j) X Y hX hY (by rwa [sub_add_cancel]) 2
  have herr : ψ.character ((Z * (X - Y)).trace -
      ((B * (X ^ 2 - Y ^ 2)).trace + (Z * X ^ 2).trace) / 2) = 1 := by
    apply (ψ.trivialOnLattice_iff 1).mpr (by omega)
    apply sub_mem_lattice F
    · exact lattice_antitone F (by omega) (trace_mem F (mul_mem F hZ hclose))
    · apply (div_mem_lattice_iff F 2 _ 0 1 h2).mpr
      apply add_mem_lattice F
      · exact lattice_antitone F (by omega) (trace_mem F (mul_mem F hB hsq))
      · exact lattice_antitone F (by omega)
          (trace_mem F (mul_mem F hZ (pow_mem F j X hX 2)))
  have hid : ((B + Z) * X).trace - ((B + Z) * X ^ 2).trace / 2 =
      ((B * Y).trace - (B * Y ^ 2).trace / 2 + (Z * Y).trace + (B * (X - Y)).trace) +
        ((Z * (X - Y)).trace - ((B * (X ^ 2 - Y ^ 2)).trace + (Z * X ^ 2).trace) / 2) := by
    simp only [add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, div_eq_mul_inv]
    ring
  rw [D.trace_quadratic (D.embedAt g) (D.trace_embedAt_eq g) x, he,
    A.trace_quadratic A.embed (trace_emb F A.E A.degree A.res A.pi A.uniformizer) y,
    hid, ContinuousAddChar.map_add_eq_mul, herr, mul_one,
    ContinuousAddChar.map_add_eq_mul, ContinuousAddChar.map_add_eq_mul]

end GL3LLC.CubicParameter
