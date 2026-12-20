import GL3LLC.SpecialFactors
import GL3LLC.WeilDeligneMultiplicativity

/-!
# The Weil–Deligne factors of a sum and a special block

We use Langlands, Theorem A (i) and (ii), p. vii, and the definition
immediately following it, on ordinary smooth Weil representations.
The monodromy correction is computed separately.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The Tate factor in the finite-sum normalization. -/
def characterEps (χ : ContinuousQuasiChar F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  lineEpsilon F (canonicalLocalQuasiCharData F χ) ψ
    (Classical.choice AdmissibleGamma.exists_admissible) s

theorem characterEps_eq (χ : ContinuousQuasiChar F) (ψ : LocalAddCharData F) (s : ℂ)
    (Γ : AdmissibleGamma F (canonicalLocalQuasiCharData F χ) ψ) :
    characterEps χ ψ s = lineEpsilon F (canonicalLocalQuasiCharData F χ) ψ Γ s :=
  lineEpsilon_independent _ _ _ _ _ _

/-- Theorem A (ii), in an arbitrary direct sum basis. -/
axiom artin_sum (V A B : FDRep ℂ (W F)) (hV : smooth F V) (hA : smooth F A) (hB : smooth F B)
    (T : V ≃ₗ[ℂ] (A × B)) (h : ∀ g v, T (V.ρ g v) = (A.ρ g (T v).1,B.ρ g (T v).2))
    (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F V ψ s = epsilon F A ψ s * epsilon F B ψ s

/-- Theorem A (i),(ii) on a finite family of shifted lines.
The parameter is the absolute-value exponent, with geometric reciprocity. -/
axiom artin_lines {n : ℕ} (V : FDRep ℂ (W F)) (hV : smooth F V)
    (T : V ≃ₗ[ℂ] (Fin n → ℂ)) (χ : Fin n → ContinuousQuasiChar F) (z : Fin n → ℂ)
    (h : ∀ g v j, T (V.ρ g v) j =
      (lift F (χ j) g : ℂ) * (residueCard F : ℂ) ^ (-(degree F g : ℂ) * z j) * T v j)
    (ψ : LocalAddCharData F) (s : ℂ) :
    epsilon F V ψ s = ∏ j, characterEps (χ j) ψ (s + z j)

theorem Parameter.Split.eps_eq {D A B : Parameter F} (h : D.Split A B)
    (Φ : W F) (ψ : LocalAddCharData F) (s : ℂ) :
    D.eps Φ ψ s = A.eps Φ ψ s * B.eps Φ ψ s := by
  have hc := h.correction_eq Φ s
  obtain ⟨T,ht,_⟩ := h
  rw [Parameter.eps,Parameter.eps,Parameter.eps,
    artin_sum D.rep A.rep B.rep D.sm A.sm B.sm T ht, hc]
  ring

def segmentEps (χ : ContinuousQuasiChar F) (m : ℕ) (π : Fˣ) (ψ : LocalAddCharData F)
    (s : ℂ) : ℂ :=
  characterCorrection χ π m s * ∏ j : Fin (m+1), characterEps χ ψ (s + weight m j.val)

theorem special_eps (χ : ContinuousQuasiChar F) (m : ℕ)
    (Φ : W F) (hΦ : degree F Φ = 1) (ψ : LocalAddCharData F) (s : ℂ) :
    (special χ m).eps Φ ψ s = segmentEps χ m (recMap F Φ) ψ s := by
  rw [Parameter.eps, special_correction χ m Φ hΦ, mul_comm,segmentEps]
  congr 1
  exact artin_lines (special χ m).rep (special χ m).sm
    (LinearEquiv.refl ℂ (Fin (m+1) → ℂ)) (fun _ => χ) (fun j => weight m j.val)
    (special_apply χ m) ψ s

@[simp] theorem segmentEps_zero (χ : ContinuousQuasiChar F) (π : Fˣ)
    (ψ : LocalAddCharData F) (s : ℂ) : segmentEps χ 0 π ψ s = characterEps χ ψ s := by
  simp [segmentEps,characterCorrection,weight]

end
end GL3LLC.Full
