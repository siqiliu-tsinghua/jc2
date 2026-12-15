module

public import J2.OuterFour.Third
public import J2.OuterFour.System

/-! # Square projection and normalization of the third primitive -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open GD Approx

variable {K : Type*} [Field K] {P Q S : Plane K} {F A B D f u v h N : K[X]} {J : K} {n t : ℕ}

open Good

def forcing (u v h : K[X]) := -(X*u^3)+2*u*v-h

def Three (f u v h N : K[X]) : Prop :=
  f*derivative N-4*derivative f*N = f*forcing u v h

theorem project_three [CharZero K] (g : expand K 2 f*derivative N-4*derivative (expand K 2 f)*N =
      expand K 2 f*(X*expand K 2 (forcing u v h))) :
    ∃ M, Three f u v h M := by
  have hh := congrArg (fun p : K[X] => p.comp (-X)) g
  simp only [sub_comp,mul_comp,deriv_neg,expand_even,X_comp,show (4:K[X]).comp (-X) = 4 by simp] at hh
  have he : (N+N.comp (-X)).comp (-X) = N+N.comp (-X) := by
    rw [add_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X,add_comm]
  obtain ⟨M,hm⟩ := even_part he
  have ht : expand K 2 f*derivative (expand K 2 M)-4*derivative (expand K 2 f)*expand K 2 M =
      2*expand K 2 f*(X*expand K 2 (forcing u v h)) := by
    rw [← hm,map_add]
    linear_combination g - hh
  rw [deriv_even,deriv_even] at ht
  refine ⟨M,?_⟩
  unfold Three
  apply expand_injective (by decide : 0 < 2)
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num) X_ne_zero)
  simp only [map_sub,map_mul,map_ofNat]
  linear_combination ht

theorem Envelope.third [CharZero K] [IsAlgClosed K] {z : K}
    (e : Envelope P f u v h z) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) : ∃ M, Three f u v h M := by
  have hf := (expand_ne_zero (R := K) (by decide : 0 < 2)).mpr
    (ne_zero_of_natDegree_gt (by rw [e.deg]; decide : 0 < f.natDegree))
  obtain ⟨N,hN⟩ := primitive_three hf e.first hn hj e.one e.two
    (D := X*expand K 2 h) (by rw [e.full.three]; ring)
  apply project_three (N := N)
  rw [hN]
  simp only [forcing,map_sub,map_add,map_neg,map_pow,map_mul,map_ofNat,expand_X]
  ring

theorem Three.rescale (e : Three f u v h N) (s l d : K) :
    Three (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
      (scale (s^3*l^3*d^10) d h) (scale (s^3*l^3*d^8) d N) := by
  unfold Three forcing at *
  have ht := congrArg (Good.dilate (d^2)) e
  simp only [scale,derivative_C_mul,derivative_dilate]
  simp only [map_sub,map_add,map_neg,map_mul,map_pow,map_ofNat,Good.dilate_X] at ht ⊢
  linear_combination C s^4*C l^3*C d^10*ht

theorem h_degree {z : K} (g : System f u v h z) (hf : f.natDegree ≤ 7) : h.natDegree ≤ 20 := by
  have ht : h = Physical.tail z f u h-C z^2*f^2*derivative u := by
    unfold Physical.tail; ring
  rw [ht]
  apply (natDegree_sub_le ..).trans
  refine max_le (g.cube.trans (by decide)) (natDegree_mul_le.trans ?_)
  have hn := natDegree_derivative_le u
  have hu := g.du
  have hl : (C z^2*f^2).natDegree ≤ 14 := by
    rw [← map_pow]
    exact (natDegree_C_mul_le ..).trans (natDegree_pow_le.trans (by omega))
  omega

theorem forcing_degree (hu : u.natDegree ≤ 7) (hv : v.natDegree ≤ 15)
    (hh : h.natDegree ≤ 20) : (forcing u v h).natDegree ≤ 22 := by
  apply (natDegree_sub_le ..).trans
  refine max_le (natDegree_add_le .. |>.trans (max_le ?_ ?_)) (hh.trans (by decide))
  · rw [natDegree_neg]
    exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_pow]; omega)
  rw [mul_assoc,← map_ofNat C]
  exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))

theorem Three.bounded [CharZero K] (e : Three f u v h N) (hf : f.natDegree = 7)
    (hg : (forcing u v h).natDegree ≤ 22) :
    ∃ M, Three f u v h M ∧ M.natDegree ≤ 23 := by
  unfold Three at e
  have ht : (theta 4 1 f N).natDegree ≤ f.natDegree+23 := by
    rw [show theta 4 1 f N = -(X*(f*forcing u v h)) by rw [theta_eq]; norm_num; linear_combination -X*e,
      natDegree_neg]
    have hl := natDegree_mul_le (p := f) (q := forcing u v h)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  obtain ⟨c,hc⟩ := integral_part (by omega : 0 < f.natDegree) (by decide) ht
  refine ⟨_,?_,hc⟩
  unfold Three
  rw [map_sub,derivative_C_mul,derivative_pow]
  norm_num [map_ofNat]
  linear_combination e

end J2.OuterFour
