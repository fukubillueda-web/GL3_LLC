import GL3LLC.FourierChartGeneric
import GL3LLC.FourierSmallProfile

/-!
# Simultaneous reduction on the lower and upper source

The lower source has pole terms A and d at the critical point, with
d zero in degree one. Retain the constant, linear correction and
positive-order section separately. The two phase identities below
hold for every field-valued point of the generic completed chart.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier.Quartic
open WittPolar LaurentEmbedding TamePower HahnSeries
noncomputable section


variable {T : Type} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [CharP T 3]

structure ChartData (T : Type) [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] where
  x : T
  s : T
  κ : T
  l : T
  w : Chart T
  ρ : Chart T
  z : Chart T

def Reduced (M m n : ℕ) (A d : T) (D : ChartData T) : Prop :=
  (9 : ℕ) • ord T D.x = ↑(2 * (M : ℤ)) ∧ (4 : ℕ) • ord T D.s = ↑(M : ℤ) ∧
  0 < M ∧ d * D.s ^ 2 ∈ ringOfIntegers T ∧ D.w ∈ small T ∧
  SourceBranch T M n m D.x D.s (-A+d) (d / (-A+d)) D.ρ D.z ∧
  ∀ (F : Type) [Field F] [CharP F 3] (i : T →+* F) (e : Chart T →+* F),
    (∀ t : ringOfIntegers T, e (chartC T t) = i t) →
    let Z := e (chartX T)
    let X := i D.x + i D.s * Z
    let b := i D.l * Z + e D.w
    i A / (1 + X) ^ m + i d / (1 + X) + i (-A+d) * (1 + X) ^ (3-m) =
      i D.κ + Z^4 + i (d * D.s^2) * Z^2 + (b^3 - b)

variable {M m n : ℕ} {A d : T} {x s : T} {r w : Chart T}

theorem make_one (n : ℕ) (hM : 0 < M) (hA : ord T A = ↑(-(M:ℤ)))
    (h : Reduction T M (-(-A)) (-A) 0 0 (-A) (-A)
      (fun y => -(-A) / (1+y) + (-A)*(1+y)^2) x s r w) :
    ∃ D : ChartData T, Reduced M 1 n A 0 D := by
  obtain ⟨ρ,z,hz⟩ := h.tame_one n hM (by rwa [ord_neg])
  refine ⟨⟨x,s,0 + phase (-(-A)) (-A) 0 x,q (-(-A)) 0 x * s,w,ρ,z⟩,
    h.center_val,h.scale_val,hM,h.quadratic,h.solution_small,?_,?_⟩
  · simpa only [add_zero,zero_div] using hz
  intro F _ _ i e he
  have hf := (h.generic_one i e he).2
  simpa only [map_zero,zero_div,add_zero,map_neg,neg_neg,pow_one,Nat.reduceSub] using hf

theorem make_two (n : ℕ) (hM : 0 < M) (hA : ord T A = ↑(-(M:ℤ)))
    (hd : ↑(-(M:ℤ)) ≤ (2:ℕ) • ord T d)
    (h : Reduction T M (-A+d) (-(A+d)) d (-d) (-d) (-(-A+d))
      (fun y => A/(1+y)^2 + d/(1+y) + (-A+d)*(1+y)) x s r w) :
    ∃ D : ChartData T, Reduced M 2 n A d D := by
  obtain ⟨ρ,z,hz⟩ := h.tame_two n hM hA hd
  refine ⟨⟨x,s,-d + phase (-A+d) (-(A+d)) d x,q (-A+d) d x * s,w,ρ,z⟩,
    h.center_val,h.scale_val,hM,h.quadratic,h.solution_small,hz,?_⟩
  intro F _ _ i e he
  simpa only [map_add,map_neg,Nat.reduceSub,pow_one] using (h.generic_two i e he).2

theorem reduce_both (M m n : ℕ) (hM : 0 < M) (A d : T)
    (hm : (m = 1 ∧ d = 0) ∨ m = 2)
    (hA : ord T A = ↑(-(M:ℤ))) (hd : ↑(-(M:ℤ)) ≤ (2:ℕ) • ord T d) :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra T L) (_ : ValuativeExtension T L)
      (_ : Module.Finite T L) (_ : IsGalois T L) (_ : CharP L 3) (D : ChartData L),
      Reduced (ramificationIndex T L * M) m n (algebraMap T L A) (algebraMap T L d) D := by
  rcases hm with ⟨rfl,rfl⟩ | rfl
  · obtain ⟨L,f,v,t,l,e,y,fin,gal,p,x,s,r,w,h⟩ :=
      reduction_one T M hM (-A) (by rwa [ord_neg])
    simp only [map_neg] at h
    refine ⟨L,f,v,t,l,e,y,fin,gal,p,?_⟩
    rw [map_zero]
    apply make_one n (Nat.mul_pos (ramificationIndex_pos T L) hM) _ h
    rw [ord_algebraMap,hA,← WithTop.coe_nsmul,nsmul_eq_mul,Nat.cast_mul,mul_neg]
  obtain ⟨L,f,v,t,l,e,y,fin,gal,p,x,s,r,w,h⟩ := reduction_two T M hM A d hA hd
  refine ⟨L,f,v,t,l,e,y,fin,gal,p,?_⟩
  apply make_two n (Nat.mul_pos (ramificationIndex_pos T L) hM) _ _ h
  · rw [ord_algebraMap,hA,← WithTop.coe_nsmul,nsmul_eq_mul,Nat.cast_mul,mul_neg]
  rw [ord_algebraMap,smul_comm (2 : ℕ) (ramificationIndex T L)]
  have he := nsmul_le_nsmul_right hd (ramificationIndex T L)
  rw [← WithTop.coe_nsmul,nsmul_eq_mul,mul_neg] at he
  simpa only [Nat.cast_mul] using he

variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem Profile.chart (P : Profile k m) (n a : ℕ) (ha : 0 < a)
    (U : k⸨X⸩) (hU : 0 < U.order) (hu : U.order = (a:ℤ)) :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra k⸨X⸩ L) (_ : ValuativeExtension k⸨X⸩ L)
      (_ : Module.Finite k⸨X⸩ L) (_ : IsGalois k⸨X⸩ L) (_ : CharP L 3)
      (D : ChartData L),
      Reduced (ramificationIndex k⸨X⸩ L * (a*m)) m n
        (algebraMap k⸨X⸩ L (embed U hU P.leading))
        (algebraMap k⸨X⸩ L (embed U hU P.lower)) D := by
  obtain ⟨hA,hd⟩ := P.subst_bounds U hU a hu
  refine reduce_both _ _ n (Nat.mul_pos ha P.positive) _ _ ?_ hA hd
  rcases P.shape with ⟨hm,he⟩ | hm
  · exact Or.inl ⟨hm, by rw [Profile.lower,he,map_zero,map_zero]⟩
  exact Or.inr hm

end
end GL3LLC.Fourier.Quartic
