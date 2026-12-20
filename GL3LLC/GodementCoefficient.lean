import GL3LLC.GodementIntegrals
import GL3LLC.CompactInducedLine

/-!
# The Godement–Jacquet coefficient from compact induction

Twisting the normalized coefficient by a determinant character preserves
its support on the inducing subgroup. The trace character law on a
positive layer also gives smoothness of the evaluation functional, since
the trace pairing becomes trivial on a sufficiently deep layer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.GodementJacquet

open Section17IwahoriPowers IwahoriUnits CompactInducedLine

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (ν : LocalQuasiCharData F)

/-- The normalized inducing function twisted by the determinant character. -/
noncomputable def coefficient (g : Group3 F) : ℂ :=
  coeff I χ g * (ν.character (Matrix.GeneralLinearGroup.det g) : ℂ)

@[simp]
theorem coefficient_one : coefficient F I χ ν 1 = 1 := by
  simp [coefficient]

@[simp]
theorem coefficient_ne_zero_iff (g : Group3 F) :
    coefficient F I χ ν g ≠ 0 ↔ g ∈ I := by
  simp [coefficient]

theorem coefficient_of_mem (g : Group3 F) (hg : g ∈ I) :
    coefficient F I χ ν g =
      (χ ⟨g, hg⟩ : ℂ) * (ν.character (Matrix.GeneralLinearGroup.det g) : ℂ) := by
  rw [coefficient, coeff_of_mem I χ hg]

theorem coefficient_inv (g : Group3 F) (hg : g ∈ I) :
    coefficient F I χ ν g⁻¹ =
      (χ ⟨g, hg⟩ : ℂ)⁻¹ * (ν.character (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ := by
  rw [coefficient_of_mem F I χ ν _ (I.inv_mem hg),
    show (⟨g⁻¹, I.inv_mem hg⟩ : I) = (⟨g, hg⟩ : I)⁻¹ from rfl]
  simp only [map_inv, Units.val_inv_eq_inv_val]

theorem coefficient_mul (g h : Group3 F) (hg : g ∈ I) (hh : h ∈ I) :
    coefficient F I χ ν (g * h) = coefficient F I χ ν g * coefficient F I χ ν h := by
  rw [coefficient_of_mem F I χ ν _ (I.mul_mem hg hh),
    coefficient_of_mem F I χ ν _ hg, coefficient_of_mem F I χ ν _ hh,
    show (⟨g * h, I.mul_mem hg hh⟩ : I) = (⟨g, hg⟩ : I) * ⟨h, hh⟩ from rfl]
  simp only [map_mul, Units.val_mul]
  ac_rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The phase condition on the inducing character produces the normalized
coefficient required by the functional equation for the twist. -/
theorem coefficient_phase (ρ : Representation ℂ (Group3 F) V)
    (hind : IsInduced I χ ρ) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (b : Group3 F) (N : ℤ) (hn : 0 < N) (hU : U F N hn ≤ I)
    (hphase : ∀ u (hu : u ∈ U F N hn),
      χ ⟨u, hU hu⟩ * ν.character (Matrix.GeneralLinearGroup.det u) =
        ψ.character (b.val * (u.val - 1)).trace) :
    LinearPhase F ψ b N hn (coefficient F I χ ν) ∧
      IsCoefficient F (twist F ρ ν.character) (coefficient F I χ ν) := by
  obtain ⟨v, l, hl, htrans⟩ := exists_coefficient I χ ρ hind
  have hc (g : Group3 F) : coefficient F I χ ν g = l (twist F ρ ν.character g v) := by
    rw [coefficient, twist_apply, map_smul, smul_eq_mul, hl, mul_comm]
  have hleft (u : Group3 F) (hu : u ∈ U F N hn) (w : V) :
      l (twist F ρ ν.character u w) =
        (ψ.character (b.val * (u.val - 1)).trace : ℂ) * l w := by
    have hx : l (ρ u w) = (χ ⟨u, hU hu⟩ : ℂ) * l w := htrans ⟨u, hU hu⟩ w
    rw [twist_apply, map_smul, smul_eq_mul, hx, ← mul_assoc,
      mul_comm (ν.character _ : ℂ), ← Units.val_mul, hphase u hu]
  refine ⟨⟨coefficient_one F I χ ν, ?_⟩, v, l, hc, ?_⟩
  · intro u hu g
    rw [hc, map_mul, Module.End.mul_apply, hleft u hu, hc]
  · obtain ⟨n, hb⟩ := exists_layer F b.val
    let M := max N ((n : ℤ) + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hm : 0 < M := hn.trans_le hNM
    have hdual : InIwahoriPower F (1 - M) b.val :=
      inIwahoriPower_antitone F (by unfold M; omega) hb
    refine ⟨U F M hm, IwahoriTopology.isOpen_U F M hm, ?_⟩
    intro u hu w
    have htr := (IwahoriTraceDual.trace_dual F ψ hψ M b.val).mpr hdual _
      ((mem_U F M hm u).mp hu)
    rw [hleft u (U_antitone F hn hm hNM hu), Matrix.trace_mul_comm, htr, Units.val_one, one_mul]

end GL3LLC.GodementJacquet
