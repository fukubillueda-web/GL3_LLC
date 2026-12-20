import GL3LLC.IwahoriInductionFormula
import GL3LLC.CloseKbar
import GL3LLC.CloseIwahoriCosets
import GL3LLC.IwahoriInduction

/-!
# The finite Godement–Jacquet sum over close local fields

For corresponding Iwahori cosets, the additive trace phase uses the
precision of the matrix layer. The inducing action passes through the
normalizer quotient, and the determinant gives a pair of corresponding
multiplicative arguments. The same finite sum thus calculates both
central values.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields.Proximity

open GodementJacquet IwahoriNormalizer IwahoriUnits IwahoriInduction
  Section17Supercuspidal Section17ClassicalDepth VectorInduction FiniteIrreducible

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {n : ℕ} (C : Proximity F L n)
  (m : ℕ) (hlim : m < 3*n) (A : Irrep (Kbar C.leftUnit m))
  (ψ : LocalAddCharData F) (φ : LocalAddCharData L)
  (hψ : ψ.conductor = -1) (hφ : φ.conductor = -1) (hadd : C.CompatibleAdd ψ φ)
  (ν : LocalQuasiCharData F) (η : LocalQuasiCharData L)
  (hmul : C.Compatible ν.character η.character)
  (S : ℕ) (hs : 0 < S) (hm : m ≤ S) (hsn : S < 3*n)
  (hd : 3 * (ν.conductor - 1) ≤ S) (hd' : 3 * (η.conductor - 1) ≤ S)
  (hρ : IsSupercuspidal (rep (K F) (inflate C.leftUnit m A)))
  (hρ' : IsSupercuspidal
    (rep (K L) (inflate C.rightUnit m (push (C.barEquiv m hlim) A))))
  (hsw : swanConductor F (indTwist (inflate C.leftUnit m A) ν) = S)
  (hsw' : swanConductor L
    (indTwist (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η) = S)

private theorem shifted_power (π : Fˣ) (hπ : ord F (π : F) = 1) (S : ℕ) (a : I F) :
    shifted π hπ S a =
      ((⟨shift π, 1, shift_layer π hπ⟩ : K F) ^ S)⁻¹ * ⟨a.val, I_le_K F a.property⟩ := by
  apply Subtype.ext
  rw [shifted_val, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]

/-- Negative powers of the marked shift carry paired representatives to
paired elements of the dual determinant shell. -/
theorem paired_shifted (a : I F) (b : I L)
    (hab : C.Paired ⟨a.val, I_le_K F a.property⟩ ⟨b.val, I_le_K L b.property⟩) :
    C.Paired (shifted C.leftUnit C.ord_leftUnit S a)
      (shifted C.rightUnit C.ord_rightUnit S b) := by
  rw [shifted_power, shifted_power]
  exact (C.paired_shift.pow S).inv.mul hab

/-- The induced trace only uses the image in the finite central quotient. -/
theorem paired_inflate_trace {g : K F} {k : K L} (h : C.Paired g k) :
    LinearMap.trace ℂ A.space (inflate C.leftUnit m A g) =
      LinearMap.trace ℂ (push (C.barEquiv m hlim) A).space
        (inflate C.rightUnit m (push (C.barEquiv m hlim) A) k) := by
  change A.rep.character (project C.leftUnit m g) =
    (push (C.barEquiv m hlim) A).rep.character (project C.rightUnit m k)
  rw [← C.barEquiv_apply m hlim h, push_character]

include hadd hmul hsn in
/-- At S below 3n, the trace lies in the additive comparison window.
The inducing trace and determinant character are also preserved. -/
theorem induction_traceTerm (a : I F) (b : I L)
    (hab : C.Paired ⟨a.val, I_le_K F a.property⟩ ⟨b.val, I_le_K L b.property⟩) :
    traceTerm (inflate C.leftUnit m A) ν S ψ C.leftUnit C.ord_leftUnit a =
      traceTerm (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η S φ
        C.rightUnit C.ord_rightUnit b := by
  have h := C.paired_shifted S a b hab
  have ht := (h.layer (shifted_layer C.leftUnit C.ord_leftUnit S a)).trace_phase (by omega) hadd
  simp only [traceTerm]
  rw [ht, hmul _ _ h.det, C.paired_inflate_trace m hlim A h.inv]

private theorem inflated_deep (π : Fˣ) (m S : ℕ) (hm : m ≤ S)
    (B : Irrep (Kbar π m)) (k : K F) (hk : k.val ∈ U F ((S : ℤ) + 1) (by positivity))
    (v : B.space) : inflate π m B k v = v := by
  apply inflate_trivial
  apply (show (U F ((m : ℤ) + 1) (by positivity)).subgroupOf (K F) ≤ denominator π m
    from le_sup_right)
  exact U_antitone F (by positivity) _ (by omega) hk

include hψ hφ hadd hmul hs hm hsn hd hd' hρ hρ' hsw hsw' in
/-- Equality of the central Godement–Jacquet factors by matching all
summands in a common indexing set of cosets. -/
theorem induction_central :
    central F (indTwist (inflate C.leftUnit m A) ν) ψ =
      central L (indTwist (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η) φ := by
  have hn : 0 < n := by omega
  obtain ⟨ι, hi, a, b, hab, hsep, hcover, hsep', hcover'⟩ := C.exists_cosets hn S hsn
  letI := PlaneEigenvector.nontrivial_of_irreducible _ A.irr
  letI := PlaneEigenvector.nontrivial_of_irreducible _ (push (C.barEquiv m hlim) A).irr
  apply Units.ext
  rw [central_trace _ ν S hs hd (inflated_deep _ m S hm A) hρ hsw ψ hψ
      C.leftUnit C.ord_leftUnit a hsep hcover,
    central_trace _ η S hs hd' (inflated_deep _ m S hm _) hρ' hsw' φ hφ
      C.rightUnit C.ord_rightUnit b hsep' hcover',
    C.residueCard_eq hn, push_dim]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    C.induction_traceTerm m hlim A ψ φ hadd ν η hmul S hsn (a i) (b i) (hab i))

include hψ hφ hadd hmul hs hm hsn hd hd' hρ hρ' hsw hsw' in
/-- Godement–Jacquet transfer for corresponding compact inductions. -/
theorem induction_epsilon (s : ℂ) :
    epsilon F (indTwist (inflate C.leftUnit m A) ν) ψ s =
      epsilon L (indTwist (inflate C.rightUnit m (push (C.barEquiv m hlim) A)) η) φ s := by
  rw [epsilon, epsilon, C.induction_central m hlim A ψ φ hψ hφ hadd ν η hmul S hs hm hsn
    hd hd' hρ hρ' hsw hsw', hsw, hsw', EpsilonPower.power, EpsilonPower.power,
    C.residueCard_eq (by omega)]

end GL3LLC.CloseFields.Proximity
