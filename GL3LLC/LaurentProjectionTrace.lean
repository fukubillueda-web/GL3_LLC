import GL3LLC.TateTrace
import GL3LLC.LaurentBoundary

/-!
# Trace of the commutator on a Laurent lattice

For multiplication by z and x, compress the two endomorphisms to
the nonnegative series and take the commutator. Its finite-rank
trace is the residue of z dx. Changing the projection onto the
same lattice leaves this trace unchanged.
-/

open scoped LaurentSeries

namespace GL3LLC.LaurentBoundary

open HahnSeries TateTrace
noncomputable section

variable {k : Type} [Field k]

abbrev Op (k : Type) [Field k] := k⸨X⸩ →ₗ[k] k⸨X⸩

def times (z : k⸨X⸩) : Op k where
  toFun x := z*x
  map_add' := mul_add z
  map_smul' c x := by rw [← C_mul_eq_smul,mul_left_comm,C_mul_eq_smul,RingHom.id_apply]

@[simp] theorem times_apply (z x : k⸨X⸩) : times z x = z*x := rfl

/-- Crossing from nonnegative to negative modes. -/
def crossing (x : k⸨X⸩) : Op k :=
  (LinearMap.id - proj k).comp ((times x).comp (proj k))

private def entry (x : k⸨X⸩) (j : ℕ) : k⸨X⸩ →ₗ[k] k where
  toFun y := (x * proj k y).coeff (-(j:ℤ)-1)
  map_add' y z := by rw [map_add,mul_add,coeff_add]
  map_smul' c y := by rw [map_smul,← C_mul_eq_smul,mul_left_comm,C_mul_eq_smul,coeff_smul,
    RingHom.id_apply]

private def pole (k : Type) [Field k] (j : ℕ) : k⸨X⸩ := single (-(j:ℤ)-1) 1

private theorem crossing_eq (x : k⸨X⸩) :
    crossing x = ∑ j ∈ Finset.range (-x.order).toNat, (entry x j).smulRight (pole k j) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.sum_apply]
  have he : (↑(-((-x.order).toNat:ℤ)) : WithTop ℤ) ≤ (x * proj k y).orderTop :=
    le_trans (by simpa using add_le_add (pole_bound x) (proj_integral y))
      orderTop_add_le_mul
  exact negative_eq_sum (x * proj k y) _ he

theorem crossing_trace (x : k⸨X⸩) : HasTrace (crossing x) 0 := by
  rw [crossing_eq]
  have hh := HasTrace.sum (Finset.range (-x.order).toNat)
    (f := fun j => (entry x j).smulRight (pole k j)) (a := fun _ => (0:k))
    (fun j _ => by
      have h : entry x j (pole k j) = 0 := by
        change (x * proj k (single (-(j:ℤ)-1) 1)).coeff _ = 0
        rw [proj_single,if_neg (by omega),mul_zero,coeff_zero]
      rw [← h]
      exact HasTrace.rankOne _ _)
  simpa using hh

/-- The two matrix elements correspond to crossing in opposite directions. -/
def block (P : Op k) (z x : k⸨X⸩) : Op k :=
  (P.comp (times z)).comp ((LinearMap.id-P).comp ((times x).comp P))

theorem block_apply (P : Op k) (z x y : k⸨X⸩) :
    block P z x y = P (z * (x * P y - P (x * P y))) := rfl

theorem block_trace (z x : k⸨X⸩) : HasTrace (block (proj k) z x) (boundary z x) := by
  change HasTrace (((proj k).comp (times z)).comp (crossing x)) _
  have hs (f : Op k) (b : ℕ → Op k) (N : ℕ) :
      f.comp (∑ i ∈ Finset.range N, b i) = ∑ i ∈ Finset.range N, f.comp (b i) := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  rw [crossing_eq,hs]
  unfold boundary
  apply HasTrace.sum
  intro j _
  let v := proj k (z * pole k j)
  have he : ((proj k).comp (times z)).comp ((entry x j).smulRight (pole k j)) =
      (entry x j).smulRight v := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul]
    rfl
  have ht : entry x j v = (x * proj k (z * single (-(j:ℤ)-1) 1)).coeff (-(j:ℤ)-1) := by
    change (x * proj k (proj k _)).coeff _ = _
    rw [proj_idem]
    rfl
  rw [he,← ht]
  exact HasTrace.rankOne _ _

def bracket (P : Op k) (z x : k⸨X⸩) : Op k :=
  block P x z - block P z x

theorem bracket_trace (z x : k⸨X⸩) :
    HasTrace (bracket (proj k) z x) (LaurentSupport.residue (z * LaurentSeries.derivative k x)) :=
  boundary_sub z x ▸ (block_trace x z).sub (block_trace z x)

def compress (P : Op k) (x : k⸨X⸩) : Op k := P.comp ((times x).comp (proj k))

theorem compressed_difference (P : Op k) (hfix : ∀ y, 0 ≤ y.orderTop → P y = y)
    (x : k⸨X⸩) : ∃ t, HasTrace (compress P x - compress (proj k) x) t := by
  have he : compress P x - compress (proj k) x = P.comp (crossing x) := by
    apply LinearMap.ext
    intro y
    change P (x * proj k y) - proj k (x * proj k y) = P (x * proj k y - proj k (x * proj k y))
    rw [map_sub,hfix _ (proj_integral _)]
  rw [he]
  exact (crossing_trace x).comp_left P

def comm (P : Op k) (z x : k⸨X⸩) : Op k :=
  (compress P z).comp (compress P x) - (compress P x).comp (compress P z)

theorem comm_diff (P : Op k) (hfix : ∀ y, 0 ≤ y.orderTop → P y = y)
    (z x : k⸨X⸩) : HasTrace (comm P z x - comm (proj k) z x) 0 := by
  obtain ⟨_,hz⟩ := compressed_difference P hfix z
  obtain ⟨_,hx⟩ := compressed_difference P hfix x
  have ht := (hz.commutator (compress P x)).sub (hx.commutator (compress (proj k) z))
  rw [sub_zero] at ht
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_sub] at ht
  convert ht using 1
  unfold comm
  abel

theorem comm_eq (P : Op k) (hint : ∀ y, 0 ≤ (P y).orderTop)
    (hfix : ∀ y, 0 ≤ y.orderTop → P y = y) (z x : k⸨X⸩) :
    comm P z x = (bracket P z x).comp (proj k) := by
  apply LinearMap.ext
  intro y
  simp only [comm,compress,bracket,LinearMap.sub_apply,LinearMap.comp_apply,times_apply,
    block_apply,proj_eq_self _ (hint _),hfix _ (proj_integral _),mul_sub,map_sub]
  rw [mul_left_comm x z]
  abel

theorem bracket_change (P : Op k) (hint : ∀ y, 0 ≤ (P y).orderTop)
    (hfix : ∀ y, 0 ≤ y.orderTop → P y = y) (z x : k⸨X⸩) (t : k)
    (ht : HasTrace (bracket P z x) t) :
    t = LaurentSupport.residue (z * LaurentSeries.derivative k x) := by
  have hfixes : (proj k).comp (bracket P z x) = bracket P z x := by
    apply LinearMap.ext
    intro y
    simp only [bracket,LinearMap.comp_apply,LinearMap.sub_apply,block_apply,map_sub,
      proj_eq_self _ (hint _)]
  obtain ⟨t',h1,h2⟩ := ht.cyclic (proj k)
  rw [hfixes] at h2
  rw [← comm_eq P hint hfix] at h1
  have hproj : comm (proj k) z x = bracket (proj k) z x := by
    rw [comm_eq _ proj_integral proj_eq_self]
    apply LinearMap.ext
    intro y
    simp only [bracket,LinearMap.comp_apply,LinearMap.sub_apply,block_apply,proj_idem]
  have h3 := (comm_diff P hfix z x).add (bracket_trace z x)
  rw [← hproj,sub_add_cancel,zero_add] at h3
  exact (ht.unique h2).trans (h1.unique h3)

end
end GL3LLC.LaurentBoundary
