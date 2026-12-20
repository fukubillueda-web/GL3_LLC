import GL3LLC.CloseFieldData
import GL3LLC.BoundedMatching
import GL3LLC.SupercuspidalMain

/-!
# Classical inputs for separate changes of base field

The two transfers below operate on different categories. Neither one
asserts any correspondence between a Weil and an automorphic object.

References and hypotheses are recorded in CitedInputSources. We use the
precisions and conventions of Ganapathy, arXiv:1305.6088, §§2.1 and 7.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CloseFields

open RankThree

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The mixed-characteristic approximation of a local function field,
Ganapathy §2, p. 5, immediately before Example 2.2. -/
axiom approximation [CharP F 3] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : CharZero K),
      Nonempty (Trunc F n ≃+* Trunc K n)

variable {F} {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Deligne §§3.5–3.7, Propositions 3.6.1 and 3.7.1. Rank-three
irreducibles of upper break less than n, in geometric reciprocity.
The action on the rank-one twist is the one induced by the indicated
uniformizer and ring isomorphism. -/
axiom deligne {n : ℕ} (C : Proximity F K n) (hn : 0 < n) :
    ∃ e : {r : WeilClass F // r.swan < 3 * n} ≃ {r : WeilClass K // r.swan < 3 * n},
      (∀ r, (e r).val.swan = r.val.swan) ∧
      (∀ r x y, C.Rel x y → r.val.det x = (e r).val.det y) ∧
      ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData K),
        ψ.conductor = -1 → φ.conductor = -1 → C.CompatibleAdd ψ φ →
        ∀ (r) (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar K),
          (canonicalLocalQuasiCharData F ν).conductor ≤ n →
          (canonicalLocalQuasiCharData K η).conductor ≤ n → C.Compatible ν η →
          ∀ s : ℂ, (r.val.twist ν).eps ψ s = ((e r).val.twist η).eps φ s

/-- Ganapathy Theorem 7.6, for GL₃ × GL₁ with depth bound M.
The precision in the theorem is n²M + n² + 4 with n = 3. -/
abbrev precision (M : ℕ) := 9 * M + 13

/-- Kazhdan transfer on supercuspidals of depth ≤ M, together with
preservation of the central character and the rank (3,1) local factor.
The twist range here is restricted to ordinary conductor at most M.
The two Rankin–Selberg L-factors for ranks (3,1) are trivial. -/
axiom kazhdan {M : ℕ} (C : Proximity F K (precision M)) (hM : 1 ≤ M) :
    ∃ e : {a : AutoClass F // a.swan ≤ 3 * M} ≃ {a : AutoClass K // a.swan ≤ 3 * M},
      (∀ a, (e a).val.swan = a.val.swan) ∧
      (∀ a x y b, C.Rel x y → (a.val.ScalarAt x b ↔ (e a).val.ScalarAt y b)) ∧
      ∀ (ψ : LocalAddCharData F) (φ : LocalAddCharData K),
        ψ.conductor = -1 → φ.conductor = -1 → C.CompatibleAdd ψ φ →
        ∀ (a) (ν : ContinuousQuasiChar F) (η : ContinuousQuasiChar K),
          (canonicalLocalQuasiCharData F ν).conductor ≤ M →
          (canonicalLocalQuasiCharData K η).conductor ≤ M → C.Compatible ν η →
          ∀ s : ℂ, (a.val.twist ν).standardEpsilon ψ s =
            ((e a).val.twist η).standardEpsilon φ s

end GL3LLC.CloseFields
