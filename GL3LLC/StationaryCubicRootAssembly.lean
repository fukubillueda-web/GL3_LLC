import GL3LLC.StrictStationaryLaurentCoordinates

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.StationaryCubicRootAssembly

open GL3LLC.StrictStationaryLaurentCoordinates
open GL3LLC.CorrectionCharacter

theorem cube_root_unique_char_three
    {k : Type*} [Field k] [CharP k 3]
    {x y z : k⸨X⸩} (hx : x ^ 3 = z) (hy : y ^ 3 = z) :
    x = y := by
  letI : CharP (k⸨X⸩) 3 :=
    CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩) 3 (by norm_num)
  have hxy : x ^ 3 = y ^ 3 := hx.trans hy.symm
  have hthree : (3 : k⸨X⸩) = 0 := CharP.cast_eq_zero k⸨X⸩ 3
  have hzero : (x - y) ^ 3 = 0 := by
    calc
      (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
        ring_nf
        simp [hthree]
      _ = 0 := sub_eq_zero.mpr hxy
  have hsub : x - y = 0 := by
    exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hzero
  exact sub_eq_zero.mp hsub

theorem normalized_coordinate_unique_of_dilated_cubes
    {k : Type*} [Field k] [CharP k 3]
    {A A' C C' W c D : k⸨X⸩}
    (hA : A ^ 3 = W) (hA' : A' ^ 3 = W)
    (hC : C ^ 3 = c) (hC' : C' ^ 3 = c) :
    normalizedCubicCoordinate A C D =
      normalizedCubicCoordinate A' C' D := by
  have hAA' : A = A' := cube_root_unique_char_three hA hA'
  have hCC' : C = C' := cube_root_unique_char_three hC hC'
  rw [hAA', hCC']

/-!
The normalized stationary calculation chooses cube roots coefficientwise in the
finite residue field.  This file records that construction explicitly.  It is
not the field/formal evaluation theorem: that theorem still requires the
primitive trace certificate recorded in `primitive_qc_field_evaluation`.
-/

theorem exists_normalized_coordinate_of_dilated_cubes
    {k : Type*} [Field k] [CharP k 3]
    (R : Nat) (cW cform : Fin (R + 1) → k)
    (D : k⸨X⸩) (hD : D ≠ 0) :
    ∃ (A C Q W c : k⸨X⸩),
      A ^ 3 = W ∧
      C ^ 3 = c ∧
      W = dilatedFiniteJet R (fun i => (cW i) ^ 3) ∧
      c = dilatedFiniteJet R (fun i => (cform i) ^ 3) ∧
      Q = normalizedCubicCoordinate A C D ∧
      Q ^ 3 = c * W / D ^ 3 := by
  let A : k⸨X⸩ := finiteLaurentExpansion R cW
  let C : k⸨X⸩ := finiteLaurentExpansion R cform
  let W : k⸨X⸩ := dilatedFiniteJet R (fun i => (cW i) ^ 3)
  let c : k⸨X⸩ := dilatedFiniteJet R (fun i => (cform i) ^ 3)
  let Q : k⸨X⸩ := normalizedCubicCoordinate A C D
  have hA : A ^ 3 = W := by
    simpa [A, W] using finiteLaurentExpansion_dilated_cube R cW
  have hC : C ^ 3 = c := by
    simpa [C, c] using finiteLaurentExpansion_dilated_cube R cform
  have hQ : Q ^ 3 = c * W / D ^ 3 := by
    exact normalizedCubicCoordinate_cube A C D W c hA hC hD
  exact ⟨A, C, Q, W, c, hA, hC, rfl, rfl, rfl, hQ⟩

/- The manuscript's coefficient c has valuation -d.  Thus its formal
   cube root is a shifted finite jet: the cube has exponents -3d+3i. -/
theorem shiftedFiniteJet_cube
    {k : Type*} [Field k] [CharP k 3]
    (s : ℤ) (R : Nat) (c : Fin (R + 1) → k) :
    (shiftedFiniteJet s R c) ^ 3 =
      HahnSeries.single (3 * s) 1 *
        dilatedFiniteJet R (fun i => (c i) ^ 3) := by
  rw [shiftedFiniteJet, mul_pow]
  have hjet :
      (finiteJet R c) ^ 3 =
        dilatedFiniteJet R (fun i => (c i) ^ 3) := by
    exact finiteLaurentExpansion_dilated_cube R c
  rw [hjet, HahnSeries.single_pow]
  simp

theorem exists_shifted_normalized_coordinate_of_dilated_cubes
    {k : Type*} [Field k] [CharP k 3]
    (R : Nat) (d : ℤ) (cW cform : Fin (R + 1) → k)
    (D : k⸨X⸩) (hD : D ≠ 0) :
    ∃ (A C Q W c : k⸨X⸩),
      A ^ 3 = W ∧
      C ^ 3 = c ∧
      W = dilatedFiniteJet R (fun i => (cW i) ^ 3) ∧
      c = HahnSeries.single (-3 * d) 1 *
          dilatedFiniteJet R (fun i => (cform i) ^ 3) ∧
      Q = normalizedCubicCoordinate A C D ∧
      Q ^ 3 = c * W / D ^ 3 := by
  let A : k⸨X⸩ := finiteLaurentExpansion R cW
  let C : k⸨X⸩ := shiftedFiniteJet (-d) R cform
  let W : k⸨X⸩ := dilatedFiniteJet R (fun i => (cW i) ^ 3)
  let c : k⸨X⸩ :=
    HahnSeries.single (-3 * d) 1 *
      dilatedFiniteJet R (fun i => (cform i) ^ 3)
  let Q : k⸨X⸩ := normalizedCubicCoordinate A C D
  have hA : A ^ 3 = W := by
    simpa [A, W] using finiteLaurentExpansion_dilated_cube R cW
  have hC : C ^ 3 = c := by
    simpa [C, c] using shiftedFiniteJet_cube (-d) R cform
  have hQ : Q ^ 3 = c * W / D ^ 3 := by
    exact normalizedCubicCoordinate_cube A C D W c hA hC hD
  exact ⟨A, C, Q, W, c, hA, hC, rfl, rfl, rfl, hQ⟩

end GL3LLC.StationaryCubicRootAssembly
