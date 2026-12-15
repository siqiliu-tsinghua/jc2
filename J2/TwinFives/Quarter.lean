module

public import J2.Poles.IntegralSimple
public import J2.Cover.Recover
public import J2.Poles.NestedSplit
public import J2.Poles.Angle

/-! # Noncancellation at the fixed point and its four conjugate neighbors -/

@[expose] public section
noncomputable section
namespace J2.TwinFives
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {A B T W : Plane K} {a b d e N M : ℕ}

open scoped Classical

theorem simple (h : Face 2 3 5 13 5 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 2 128 6 v) :
    12*v^2*((derivative f).eval z)^3 = J/2 := by
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,R,hf,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 3) (b := 1) (d := 2) (by decide +kernel) (by decide) rfl rfl
    (by decide) rfl (by decide) hg hv
  have he : (derivative f).eval z = g.eval z := by rw [hg,pow_one]; simp [derivative_mul]
  rw [he]
  simpa using hf.simple_integral hd hr ht

theorem quarter (h : Face 2 3 5 13 5 P Q f J) (ho : Orbits f L 4 1)
    (hl : Opposite.masses L = [1]) (hp : Cover.Character 1 4 2 P)
    (hq : Cover.Character 1 4 3 Q) (hv : AtIndex P Q 10 128 6 0) : False := by
  obtain ⟨z,hz,hm,hu⟩ := ho.one_class hl
  have hz' : z ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr (by omega)
  have h₀ : (0:K) ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr
    (by rw [ho.order_zero]; decide)
  have he (t : K) (ht : t ∈ f.roots.toFinset) : f.rootMultiplicity t = 1 := by
    by_cases hn : t = 0
    · rw [hn,ho.order_zero]
    rw [ho.order hn,hu t hn ((GD.root_mem h.monic.ne_zero).mp ht),← ho.order hz,hm]
  have hd : f.roots.toFinset.card = 5 := by
    have hh := GD.degree_sum f
    rw [h.degree,Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,mul_one] at hh
    exact hh
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 2) (m := 5) (c := 1)
    (by simpa using h.first) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have ht (t : K) (ht : t ∈ f.roots.toFinset) :
      Value (center t P) (center t Q) 2 128 6 (w t) := by
    have hh := hw t ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht))
    rw [he t ht] at hh
    exact hh
  have hh : ∑ t ∈ f.roots.toFinset.erase 0, w t = ∑ _t ∈ f.roots.toFinset.erase 0, w z := by
    refine Finset.sum_congr rfl fun t hh => ?_
    obtain ⟨hn,h'⟩ := Finset.mem_erase.mp hh
    exact (Cover.agree hp hq (by decide) (a := 1) (by decide) (by decide) (by decide)
      (by decide) hz (hu t hn ((GD.root_mem h.monic.ne_zero).mp h')) (ht z hz') (ht t h')).symm
  rw [← Finset.add_sum_erase _ w h₀,hh,Finset.sum_const,Finset.card_erase_of_mem h₀,hd,
    nsmul_eq_mul] at hs
  norm_num at hs
  have hc := ho.total
  rw [h.degree] at hc
  have hf : f = C (L.coeff 1)*X^5+C (L.coeff 0)*X := by
    conv_lhs => rw [ho.split,eq_X_add_C_of_natDegree_le_one (by omega : L.natDegree ≤ 1)]
    rw [map_add,map_mul,expand_X,expand_C,expand_C]
    ring
  have h₁ : L.coeff 1*z^4+L.coeff 0 = 0 := by
    have hu := (mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz')
    rw [IsRoot,hf,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_mul,eval_C,eval_X] at hu
    apply mul_left_cancel₀ hz
    linear_combination hu
  have hr := simple h hm (ht z hz')
  have hr' := simple h ho.order_zero (ht 0 h₀)
  have hj : (derivative f).eval z = -4*L.coeff 0 := by
    norm_num [hf,derivative_mul,derivative_pow,map_ofNat]
    linear_combination 5*h₁
  rw [hj] at hr
  rw [show w 0 = -4*w z by linear_combination hs] at hr'
  norm_num [hf,derivative_mul,derivative_pow,map_ofNat] at hr'
  apply h.jn
  linear_combination -2/5*hr-8/5*hr'

end J2.TwinFives
