import GL3LLC.InduceSimpleCharacter

/-!
# Uniqueness of the extending field character

For `lem:adapted-character-parametrization`, any occurring character
gives an intertwiner by evaluating a nonzero eigenfunction. For two
adapted characters extending the same simple character this element
intertwines that simple character. The common plane formula at an even
jump forces the intertwiner into the inducing subgroup. The two field
characters then coincide.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CompactInducedLine

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The two characters agree after conjugation on the subgroup where
both values are defined. -/
def IntertwinesPair (I : Subgroup G) (χ : I →* ℂˣ)
    (I' : Subgroup G) (χ' : I' →* ℂˣ) (g : G) : Prop :=
  ∀ k (hk : k ∈ I') (hc : g * k * g⁻¹ ∈ I), χ ⟨g * k * g⁻¹, hc⟩ = χ' ⟨k, hk⟩

/-- At any nonzero value of an eigenfunction, its left and right
transformation laws give the required intertwining equality. -/
theorem intertwines_of_occurs (I : Subgroup G) (χ : I →* ℂˣ)
    (I' : Subgroup G) (χ' : I' →* ℂˣ) (ρ : Representation ℂ G V)
    (hind : IsInduced I χ ρ) (hocc : CompactLineCriterion.Occurs ρ I' χ') :
    ∃ g : G, IntertwinesPair I χ I' χ' g := by
  obtain ⟨e, he⟩ := hind
  obtain ⟨v, hv, hvχ⟩ := hocc
  obtain ⟨g, hg⟩ : ∃ g : G, (e v).val g ≠ 0 := by
    by_contra! h
    exact hv (e.injective ((Subtype.ext (funext h)).trans (map_zero e).symm))
  refine ⟨g, fun k hk hc => Units.ext (mul_right_cancel₀ hg ?_)⟩
  have hr := he k v
  rw [hvχ ⟨k, hk⟩, map_smul] at hr
  have hl := (e v).property.1 ⟨g * k * g⁻¹, hc⟩ g
  change (e v).val (g * k * g⁻¹ * g) = _ at hl
  rw [inv_mul_cancel_right] at hl
  exact hl.symm.trans (congrArg (fun f : space I χ => f.val g) hr.symm)

theorem IntertwinesPair.restrict {I I' : Subgroup G} {χ : I →* ℂˣ} {χ' : I' →* ℂˣ}
    {g : G} (hg : IntertwinesPair I χ I' χ' g) (H : Subgroup G) (θ : H →* ℂˣ)
    (hle : H ≤ I) (hle' : H ≤ I')
    (hχ : χ.comp (Subgroup.inclusion hle) = θ)
    (hχ' : χ'.comp (Subgroup.inclusion hle') = θ) :
    ClassicalIntertwining.Intertwines H θ g := by
  intro k hk hc
  exact (DFunLike.congr_fun hχ ⟨_, hc⟩).symm.trans
    ((hg k (hle' hk) (hle hc)).trans (DFunLike.congr_fun hχ' ⟨_, hk⟩))

theorem IntertwinesPair.eq_of_mem {I I' : Subgroup G} {χ : I →* ℂˣ} {χ' : I' →* ℂˣ}
    {g : G} (hg : IntertwinesPair I χ I' χ' g) (hgi : g ∈ I)
    (k : G) (hk : k ∈ I) (hk' : k ∈ I') : χ ⟨k, hk⟩ = χ' ⟨k, hk'⟩ := by
  have hc := I.mul_mem (I.mul_mem hgi hk) (I.inv_mem hgi)
  exact (ClassicalIntertwining.self I χ g hgi k hk hc).symm.trans (hg k hk' hc)

end GL3LLC.CompactInducedLine

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CompactInducedLine CompactLineCriterion

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (m : ℕ) (hm : 0 < m) (hp : ¬ 3 ∣ m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hchar : residueCharacteristic F = 3)
  (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (θ : simpleGroup F E hdeg hres pi hpi m →* ℂˣ) (hs : SimpleAdapted F E hdeg hres pi hpi m ψ β θ)
  (ξ : ContinuousQuasiChar E) (ha : Agrees F E hdeg hres pi hpi m θ ξ)
  (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  (ξ' : ContinuousQuasiChar E) (ha' : Agrees F E hdeg hres pi hpi m θ ξ')
  (I' : Subgroup (Group3 F)) (χ' : I' →* ℂˣ)
  (htype' : Adapted F E hdeg hres pi hpi ψ m β ξ' I' χ')

include hm hp hψ hchar hβ hs ha htype ha' htype' in
/-- Intertwining of two inducing characters above the same simple
character already forces the conjugating element into the first
inducing subgroup. -/
theorem adapted_intertwiner_mem (g : Group3 F) (hg : IntertwinesPair I χ I' χ' g) : g ∈ I := by
  obtain ⟨hle, hχ⟩ := restriction_eq_of_agrees F E hdeg hres pi hpi m hm ψ hψ hchar β hβ
    θ hs ξ ha I χ htype
  obtain ⟨hle', hχ'⟩ := restriction_eq_of_agrees F E hdeg hres pi hpi m hm ψ hψ hchar β hβ
    θ hs ξ' ha' I' χ' htype'
  have hJ := simple_intertwining F E hdeg hres pi hpi m hm hp ψ hψ β hβ θ hs.1 g
    (hg.restrict _ θ hle hle' hχ hχ')
  have hmem (j : ℕ) (hj : 0 < j) (he : (m + 1) / 2 = j) :
      g ∈ fieldLayer F E hdeg hres pi hpi j hj := by
    subst j
    exact hJ
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨h, he⟩ := he
    have he' : m = 2 * h := by omega
    have hh : 0 < h := by omega
    have hβ' : ord E β = ((-((2 * h : ℕ) : ℤ)) : WithTop ℤ) := he' ▸ hβ
    have hJ' := hmem h hh (by omega)
    rw [even_group F E hdeg hres pi hpi m ψ β ξ I χ htype h hh he']
    by_contra hn
    obtain ⟨k, hk⟩ := phase_moves F E hdeg hres pi hpi h hh ψ hψ hchar (by omega) β hβ' g hJ' hn
    obtain ⟨hK, hphase⟩ := (htype.2.2 h hh he').2
    obtain ⟨hK', hphase'⟩ := (htype'.2.2 h hh he').2
    have hc := plane_normal F E hdeg hres pi hpi h hh g hJ' k.val k.property
    have hv := hg k.val (hK' k.property) (hK hc)
    rw [hphase _ hc, hphase' _ k.property] at hv
    exact hk hv
  · rw [odd_group F E hdeg hres pi hpi m hm ψ β ξ I χ htype ho]
    obtain ⟨r, hr⟩ := ho
    exact hmem _ _ (by omega)

include hm hp hψ hchar hβ hs ha htype ha' htype'

/-- Intertwining is enough to identify the two field quasi-characters,
since their common field subgroup lies in both inducing subgroups. -/
theorem adapted_unique_of_intertwining (g : Group3 F) (hg : IntertwinesPair I χ I' χ' g) :
    ξ = ξ' := by
  have hgi := adapted_intertwiner_mem F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ
    θ hs ξ ha I χ htype ξ' ha' I' χ' htype' g hg
  apply ContinuousMonoidHom.ext
  intro t
  obtain ⟨ht, he⟩ := htype.1 t
  obtain ⟨ht', he'⟩ := htype'.1 t
  exact he.symm.trans ((hg.eq_of_mem hgi _ ht ht').trans he')

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ)

include hind in
/-- No other extending field character can occur through an adapted line
in a given compact induction. -/
theorem adapted_unique_of_occurs (hocc : Occurs ρ I' χ') : ξ = ξ' := by
  obtain ⟨g, hg⟩ := intertwines_of_occurs I χ I' χ' ρ hind hocc
  exact adapted_unique_of_intertwining F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ
    θ hs ξ ha I χ htype ξ' ha' I' χ' htype' g hg

include hind in
/-- For fixed adapted simple-character data the extending quasi-character
is uniquely determined by the induced representation. -/
theorem adapted_unique (hind' : IsInduced I' χ' ρ) : ξ = ξ' :=
  adapted_unique_of_occurs F E hdeg hres pi hpi m hm hp ψ hψ hchar β hβ
    θ hs ξ ha I χ htype ξ' ha' I' χ' htype' ρ hind (CompactInducedLine.occurs I' χ' ρ hind')

end GL3LLC.AutomorphicCubic
