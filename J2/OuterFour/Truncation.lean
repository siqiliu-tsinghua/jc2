module

public import J2.OuterFour.Contacts

/-! # Homogeneous constraints on the first two corrections -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open Variation

variable {K : Type*} [Field K] {f u v h : K[X]} {z J r a b c d k w p e t l : K}
variable {N M : K[X]}

/-- Conditions homogeneous for weights one and two. The primitive polynomials
are explicit so their reductions can participate in the nonzero family. -/
structure Truncation (f u v N M : K[X]) (t k r a b c d w : K) : Prop where
  du : u.natDegree ≤ 7
  dv : v.natDegree ≤ 15
  dn : N.natDegree ≤ 8
  dm : M.natDegree ≤ 24
  one : One f u N
  two : Two f u v M
  dispersion : (Physical.dispersion t f u v).natDegree ≤ 8
  test : Contacts 1 f u v r a b c d k w

theorem Problem.truncate [CharZero K] {H : K[X]} {j : ℕ} (g : Problem j H f u v h t J) :
    ∃ N M r a b c d w, Truncation f u v N M t 1 r a b c d w := by
  obtain ⟨N,hn,dn⟩ := g.system.first
  obtain ⟨M,hm,dm⟩ := g.system.second
  obtain ⟨r,a,b,c,d,w,hc⟩ := g.outer.contacts
  exact ⟨_,_,_,_,_,_,_,_,g.system.du,g.system.dv,dn,dm,hn,hm,g.system.quad,hc⟩

theorem weight_row (l : K) (f u v : K[X]) (z : K) {j : ℕ} (hj : j ≤ 3) (i : ℕ) :
    (atRoot z (row f (C l*u) (C (l^2)*v) 0 j)).coeff i =
      l^j*(atRoot z (row f u v 0 j)).coeff i := by
  have hr := row_scale f u v 0 1 l 1 hj
  simp [scale,Good.dilate,-map_pow] at hr
  rw [hr,atRoot,mul_comp,C_comp,coeff_C_mul]
  rfl

theorem Contacts.weight (g : Contacts z f u v r a b c d k w) (l : K) :
    Contacts z f (C l*u) (C (l^2)*v) r a (l*b) c (l*d) (l*k) w := by
  have hl (i : ℕ) : lin z f (C l*u) i = l * lin z f u i := by
    have h := weight_row l f u v z (by decide : 1 ≤ 3) (9+i)
    rw [pow_one] at h
    exact h
  have hq (i : ℕ) : quad z f (C l*u) (C (l^2)*v) i = l^2*quad z f u v i :=
    weight_row l f u v z (by decide : 2 ≤ 3) (6+i)
  have hu : low z f (C l*u) = l * low z f u := by
    have h := weight_row l f u v z (by decide : 1 ≤ 3) 8
    rw [pow_one] at h
    exact h
  refine ⟨g.base,by rw [hu,g.small,mul_zero],⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,g.angle⟩
  all_goals simp only [hl,hq]
  · linear_combination l*g.first.zero
  · linear_combination l*g.first.one
  · linear_combination l*g.first.two
  · linear_combination l*g.first.three
  · linear_combination l^2*g.second.zero
  · linear_combination l^2*g.second.one
  · linear_combination l^2*g.second.two
  linear_combination l^2*g.second.three

theorem Truncation.weight (g : Truncation f u v N M t k r a b c d w) (l : K) :
    Truncation f (C l*u) (C (l^2)*v) (C l*N) (C (l^2)*M)
      (l*t) (l*k) r a (l*b) c (l*d) w := by
  refine ⟨(natDegree_C_mul_le ..).trans g.du,(natDegree_C_mul_le ..).trans g.dv,
    (natDegree_C_mul_le ..).trans g.dn,(natDegree_C_mul_le ..).trans g.dm,?_,?_,?_,
    g.test.weight l⟩
  · simpa [scale,Good.dilate] using g.one.scale_eq 1 l 1
  · simpa [scale,Good.dilate] using g.two.scale_eq 1 l 1
  rw [show Physical.dispersion (l*t) f (C l*u) (C (l^2)*v) =
      C (l^2)*Physical.dispersion t f u v by
    unfold Physical.dispersion; rw [map_mul,map_pow]; ring]
  exact (natDegree_C_mul_le ..).trans g.dispersion

end J2.OuterFour
