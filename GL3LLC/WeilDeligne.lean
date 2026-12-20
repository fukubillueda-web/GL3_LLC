import GL3LLC.SupercuspidalAll

/-!
# Frobenius-semisimple Weil–Deligne parameters

We use inverse geometric reciprocity. The degree of a geometric Frobenius
is one. The space WD₃ is a quotient by intertwiners of both operators.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open LocalWeil CubicInductionConstant

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

def degree (g : W F) : ℤ := unitOrder F (recMap F g)

def modulus (g : W F) : ℂ := (residueCard F : ℂ) ^ (-(degree F g))

theorem residue_ne_zero : (residueCard F : ℂ) ≠ 0 := by
  letI := residueFieldFintype F
  have h : 0 < residueCard F := Fintype.card_pos
  exact_mod_cast h.ne'

theorem modulus_ne_zero (g : W F) : modulus F g ≠ 0 :=
  zpow_ne_zero _ (residue_ne_zero F)

theorem degree_mul (g h : W F) : degree F (g*h) = degree F g + degree F h := by
  apply WithTop.coe_injective
  unfold degree
  rw [WithTop.coe_add, ← ord_coe_eq_unitOrder, ← ord_coe_eq_unitOrder,
    ← ord_coe_eq_unitOrder, map_mul, Units.val_mul, ord_mul]

@[simp] theorem degree_one : degree F 1 = 0 := by
  have h := degree_mul F 1 1
  rw [one_mul] at h
  omega

theorem degree_zero_iff (g : W F) : degree F g = 0 ↔ g ∈ inertia F := by
  rw [mem_inertia_iff_recMap_mem_unitGroup, mem_unitGroup_iff_ord_eq_zero,
    ord_coe_eq_unitOrder, WithTop.coe_eq_zero]
  rfl

theorem geometric_exists : ∃ g, degree F g = 1 := by
  obtain ⟨x,hx⟩ := exists_ord_eq F 1
  let π := Units.mk0 x ((ord_ne_top_iff F).mp (by simp [hx]))
  obtain ⟨g,hg⟩ := (reciprocity F).1 π
  refine ⟨g, WithTop.coe_injective ?_⟩
  rw [degree, ← ord_coe_eq_unitOrder,hg]
  exact hx

/-- An honest representation, with the nilpotent and Frobenius conditions. -/
structure Parameter where
  rep : FDRep ℂ (W F)
  sm : smooth F rep
  ss : ∃ Φ : W F, degree F Φ = 1 ∧ Module.End.IsSemisimple (rep.ρ Φ)
  N : Module.End ℂ rep
  nil : IsNilpotent N
  cov : ∀ (w : W F) (v : rep), rep.ρ w (N v) = modulus F w • N (rep.ρ w v)

variable {F}

namespace Parameter

def dim (D : Parameter F) : ℕ := Module.finrank ℂ D.rep

/-- The equivalence intertwines the Weil action and the monodromy. -/
def Isomorphic (D E : Parameter F) : Prop :=
  ∃ T : D.rep ≃ₗ[ℂ] E.rep,
    (∀ (g : W F) (v : D.rep), T (D.rep.ρ g v) = E.rep.ρ g (T v)) ∧
    ∀ v : D.rep, T (D.N v) = E.N (T v)

@[refl] theorem Isomorphic.refl (D : Parameter F) : Isomorphic D D :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl,fun _ => rfl⟩

@[symm] theorem Isomorphic.symm {D E : Parameter F} (h : D.Isomorphic E) : E.Isomorphic D := by
  obtain ⟨T,hg,hN⟩ := h
  refine ⟨T.symm,?_,?_⟩
  · intro g v
    apply T.injective
    rw [T.apply_symm_apply,hg,T.apply_symm_apply]
  · intro v
    apply T.injective
    rw [T.apply_symm_apply,hN,T.apply_symm_apply]

@[trans] theorem Isomorphic.trans {D E H : Parameter F}
    (h : D.Isomorphic E) (k : E.Isomorphic H) : D.Isomorphic H := by
  obtain ⟨T,ht,hn⟩ := h
  obtain ⟨S,hs,hm⟩ := k
  exact ⟨T.trans S, fun g v => (congrArg S (ht g v)).trans (hs g (T v)),
    fun v => (congrArg S (hn v)).trans (hm (T v))⟩

instance setoid : Setoid (Parameter F) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl,Isomorphic.symm,Isomorphic.trans⟩

theorem Isomorphic.dim_eq {D E : Parameter F} (h : D.Isomorphic E) : D.dim = E.dim := by
  obtain ⟨T,_⟩ := h
  exact T.finrank_eq

def det (D : Parameter F) : ContinuousQuasiChar F :=
  (determinant_lift F D.rep D.sm).choose

theorem det_spec (D : Parameter F) : determinantCharacter D.rep = lift F D.det :=
  (determinant_lift F D.rep D.sm).choose_spec

theorem Isomorphic.det_eq {D E : Parameter F} (h : D.Isomorphic E) : D.det = E.det := by
  obtain ⟨T,ht,_⟩ := h
  apply lift_injective F
  rw [← D.det_spec,← E.det_spec]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det (D.rep.ρ g) = LinearMap.det (E.rep.ρ g)
  have he : T.toLinearMap ∘ₗ D.rep.ρ g ∘ₗ T.symm.toLinearMap = E.rep.ρ g := by
    ext v
    simp [ht]
  rw [← he,LinearMap.det_conj]

theorem semisimple_smul {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} (hf : f.IsSemisimple) (z : ℂˣ) :
    ((z : ℂ) • f).IsSemisimple := by
  rw [Module.End.isSemisimple_iff] at hf ⊢
  intro p hp
  have hp' : p ∈ f.invtSubmodule := by
    intro v hv
    have h : (z : ℂ) • f v ∈ p := hp hv
    simpa [smul_smul,z.ne_zero] using p.smul_mem (z : ℂ)⁻¹ h
  obtain ⟨q,hq,hc⟩ := hf p hp'
  exact ⟨q,fun v hv => q.smul_mem (z : ℂ) (hq hv),hc⟩

def twist (D : Parameter F) (ν : ContinuousQuasiChar F) : Parameter F where
  rep := MonomialInduction.twist D.rep (lift F ν)
  sm := smooth_twist F D.rep ν D.sm
  ss := by
    obtain ⟨Φ,hΦ,h⟩ := D.ss
    exact ⟨Φ,hΦ,semisimple_smul (f := D.rep.ρ Φ) h (lift F ν Φ)⟩
  N := D.N
  nil := D.nil
  cov := by
    intro g v
    change (lift F ν g : ℂ) • D.rep.ρ g (D.N v) =
      modulus F g • D.N ((lift F ν g : ℂ) • D.rep.ρ g v)
    rw [D.cov,map_smul,smul_comm]

@[simp] theorem dim_twist (D : Parameter F) (ν : ContinuousQuasiChar F) :
    (D.twist ν).dim = D.dim := rfl

theorem Isomorphic.twist {D E : Parameter F} (h : D.Isomorphic E)
    (ν : ContinuousQuasiChar F) : (D.twist ν).Isomorphic (E.twist ν) := by
  obtain ⟨T,ht,hn⟩ := h
  refine ⟨T,?_,hn⟩
  intro g v
  change T ((lift F ν g : ℂ) • D.rep.ρ g v) = (lift F ν g : ℂ) • E.rep.ρ g (T v)
  rw [map_smul, ht]

end Parameter

abbrev WDClass (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := Quotient (Parameter.setoid (F := F))

def Parameter.cls (D : Parameter F) : WDClass F := Quotient.mk _ D

theorem Parameter.cls_eq_iff (D E : Parameter F) : D.cls = E.cls ↔ D.Isomorphic E :=
  Quotient.eq

def WDClass.dim : WDClass F → ℕ := Quotient.lift Parameter.dim
  (fun _ _ h => Parameter.Isomorphic.dim_eq h)

def WDClass.det : WDClass F → ContinuousQuasiChar F := Quotient.lift Parameter.det
  (fun _ _ h => Parameter.Isomorphic.det_eq h)

def WDClass.twist (d : WDClass F) (ν : ContinuousQuasiChar F) : WDClass F :=
  Quotient.map (fun D : Parameter F => D.twist ν) (fun D E h => Parameter.Isomorphic.twist (D := D) (E := E) h ν) d

@[simp] theorem WDClass.dim_twist (d : WDClass F) (ν : ContinuousQuasiChar F) :
    (d.twist ν).dim = d.dim := by
  induction d using Quotient.inductionOn
  rfl

abbrev WD₃ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] := {d : WDClass F // d.dim = 3}

def WD₃.twist (d : WD₃ F) (ν : ContinuousQuasiChar F) : WD₃ F :=
  ⟨d.val.twist ν, by rw [WDClass.dim_twist,d.property]⟩

end
end GL3LLC.Full
