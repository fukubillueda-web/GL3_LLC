import GL3LLC.WeilCentralScale
import GL3LLC.RankThreeMatching
import GL3LLC.NormalizedAdditiveExistence
import GL3LLC.AdditiveScaleTransitive

/-!
# Independence of the nontrivial additive character

At the central point we use the two classical transformation laws for
the individual factors. Away from the central point the exponent of q
changes by three times the order of the scaling element.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.RankThree

open LocalWeil EpsilonPower Section17ClassicalDepth

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The self-dual central-value identity for Weil representations.
Tate §3.6, as stated by Gan–Gross–Prasad, p. 16.
https://smf.emath.fr/system/files/filepdf/smf_ast_1-109.pdf -/
theorem Weil.central_scale (R : Weil F) (ψ : LocalAddCharData F) (c : Fˣ) :
    LocalWeil.central F R.rep (scaleAddCharData F ψ c) =
      R.det c * LocalWeil.central F R.rep ψ :=
  central_additive_scale R.rep R.sm R.det R.det_spec ψ c

/-- The standard central-value identity for GL₃. Henniart §2.5, p. 15
identifies the standard factor with the pair against the trivial line.
For the local change of character see Cogdell–Piatetski-Shapiro,
proof of Lemma 2.1, pp. 161–163, specialized at s = 1/2.
https://www.numdam.org/item/10.24033/msmf.295.pdf
https://www.numdam.org/item/PMIHES_1994__79__157_0.pdf -/
axiom Auto.central_scale (A : Auto F) (ω : ContinuousQuasiChar F)
    (h : A.Scalar ω) (ψ : LocalAddCharData F) (c : Fˣ) :
    GodementJacquet.central F A.rep (scaleAddCharData F ψ c) =
      ω c * GodementJacquet.central F A.rep ψ

/-- The arbitrary-conductor version of the standard automorphic epsilon
factor, with the exponent of Henniart §2.4(ii), p. 14. -/
noncomputable def Auto.standardEpsilon (A : Auto F) (ψ : LocalAddCharData F) (s : ℂ) : ℂ :=
  (GodementJacquet.central F A.rep ψ : ℂ) *
    power F ((swanConductor F A.rep : ℤ) + 3 + 3 * ψ.conductor) s

noncomputable def AutoClass.standardEpsilon (a : AutoClass F)
    (ψ : LocalAddCharData F) (s : ℂ) : ℂ := a.out.standardEpsilon ψ s

theorem AutoClass.epsilon_normalized (a : AutoClass F)
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (s : ℂ) :
    a.standardEpsilon ψ s = a.eps ψ s := by
  unfold standardEpsilon Auto.standardEpsilon eps GodementJacquet.epsilon
  rw [hψ]
  congr 2
  ring

theorem Auto.standardEpsilon_cls (A : Auto F) {ω : ContinuousQuasiChar F}
    (h : A.Scalar ω) (φ : LocalAddCharData F) (s : ℂ) :
    A.cls.standardEpsilon φ s = A.standardEpsilon φ s := by
  obtain ⟨ψ,hψ⟩ := CubicResidueData.exists_conductor_neg_one F
  obtain ⟨c,rfl⟩ := AdditiveScale.transitive F ψ φ
  have hh : A.cls.out.Scalar ω := by
    apply (A.cls.out.scalar_cls ω).mp
    rw [show A.cls.out.cls = A.cls from Quotient.out_eq A.cls]
    exact h
  have he := A.eps_cls ψ hψ (1/2)
  simp only [AutoClass.eps,GodementJacquet.epsilon,power_half,mul_one] at he
  have hs : swanConductor F A.cls.out.rep = swanConductor F A.rep := A.swan_cls ψ hψ
  unfold AutoClass.standardEpsilon standardEpsilon
  rw [hs,central_scale A.cls.out ω hh,central_scale A ω h,Units.val_mul,Units.val_mul,he]

private theorem power_add (m n : ℤ) (s : ℂ) :
    power F (m+n) s = power F m s * power F n s := by
  have hq : (residueCard F : ℂ) ≠ 0 := by
    letI := residueFieldFintype F
    exact_mod_cast (Fintype.card_pos (α := ResidueField F)).ne'
  rw [power,power,power,Int.cast_add,add_mul,Complex.cpow_add _ _ hq]

theorem AutoClass.epsilon_scale (a : AutoClass F) (ω : ContinuousQuasiChar F)
    (h : a.Scalar ω) (ψ : LocalAddCharData F) (c : Fˣ) (s : ℂ) :
    a.standardEpsilon (scaleAddCharData F ψ c) s =
      (ω c : ℂ) * a.standardEpsilon ψ s * power F (3 * unitOrder F c) s := by
  obtain ⟨A,rfl⟩ := Auto.cls_surjective a
  have ha : A.Scalar ω := h
  rw [A.standardEpsilon_cls ha, A.standardEpsilon_cls ha]
  unfold Auto.standardEpsilon
  rw [A.central_scale ω ha,Units.val_mul,scaleAddCharData_conductor,mul_add,
    ← add_assoc,power_add (F := F) _ (3 * unitOrder F c)]
  ring

theorem WeilClass.epsilon_scale (r : WeilClass F) (ψ : LocalAddCharData F) (c : Fˣ) (s : ℂ) :
    r.eps (scaleAddCharData F ψ c) s =
      (r.det c : ℂ) * r.eps ψ s * power F (3 * unitOrder F c) s := by
  obtain ⟨R,rfl⟩ := Weil.cls_surjective r
  rw [Weil.eps_cls,Weil.eps_cls,Weil.det_cls]
  unfold LocalWeil.epsilon
  rw [R.central_scale,Units.val_mul,R.dim,scaleAddCharData_conductor,mul_add,← add_assoc]
  norm_num
  rw [power_add (F := F) _ (3 * unitOrder F c)]
  ring

/-- Equation (combined-matching) with an arbitrary nontrivial additive character. -/
def StandardMatch (ψ : LocalAddCharData F) (a : AutoClass F) (r : WeilClass F) : Prop :=
  a.Scalar r.det ∧ ∀ (ν : ContinuousQuasiChar F) (s : ℂ),
    (r.twist ν).eps ψ s = (a.twist ν).standardEpsilon ψ s

theorem standardMatch_iff (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (a : AutoClass F) (r : WeilClass F) : StandardMatch ψ a r ↔ Match ψ a r := by
  simp only [StandardMatch,Match,AutoClass.epsilon_normalized _ ψ hψ]

theorem StandardMatch.change {ψ : LocalAddCharData F} {a : AutoClass F}
    {r : WeilClass F} (h : StandardMatch ψ a r) (φ : LocalAddCharData F) :
    StandardMatch φ a r := by
  obtain ⟨c,rfl⟩ := AdditiveScale.transitive F ψ φ
  refine ⟨h.1,fun ν s => ?_⟩
  have ht : (a.twist ν).Scalar (r.twist ν).det := by
    rw [WeilClass.det_twist]
    exact AutoClass.scalar_twist h.1 ν
  rw [WeilClass.epsilon_scale,AutoClass.epsilon_scale _ _ ht,h.2]

theorem additive_independence (ψ φ : LocalAddCharData F) (a : AutoClass F) (r : WeilClass F) :
    StandardMatch ψ a r ↔ StandardMatch φ a r :=
  ⟨fun h => h.change φ,fun h => h.change ψ⟩

end GL3LLC.RankThree
