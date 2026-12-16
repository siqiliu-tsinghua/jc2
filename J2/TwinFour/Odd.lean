module

public import J2.TwinFour.Even

/-! # Centering only the three highest rows of the odd source -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def quartic (k h s t : K) :=
  MvPolynomial.C k*q.F^2+MvPolynomial.C h*q.F+
    x K^1*vertical (C s)+x K^0*vertical (C t)

theorem odd_shape (a b c J : K) :
    q.oddSource a b c J = q.quartic (J*(3*b*a^2+b^3)) (6*J*b*a*c)
      (-4*J*b^3*q.left*q.right) (3*J*b*c^2) := by
  simp only [oddSource,quartic,affine,D,vertical_C,map_mul,map_add,map_pow,map_neg,map_ofNat]
  ring

theorem quad_rows (k h s t : K) :
    coeffX (q.quartic k h s t) 4 = C k ∧
    coeffX (q.quartic k h s t) 3 = -2*C q.drift*C k ∧
    coeffX (q.quartic k h s t) 2 = C k*(C q.drift^2-2*X)+C h := by
  have hf : q.F = x K^2*vertical 1-x K^1*vertical (C q.drift)-x K^0*vertical X := by
    simp [F,mul_comm]
  have hv (i : ℕ) : coeffX q.F i =
      ((if i = 2 then 1 else 0)-(if i = 1 then C q.drift else 0))-
        (if i = 0 then X else 0) := by
    rw [hf,coeffX_sub,coeffX_sub,coeffX_x_vertical,coeffX_x_vertical,coeffX_x_vertical]
  simp only [quartic,coeffX_add,coeff_scale,coeffX_x_vertical,sq q.F]
  simp only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,hv]
  norm_num
  ring_nf
  simp

variable [CharZero K]

set_option maxHeartbeats 800000 in
theorem shifted {A B D H F I : K[X]} (ha : A.natDegree = 8) (hb : B.natDegree = 12)
    (hd : D.natDegree ≤ 8) (hdisc : (Quartic.disc A D F).natDegree ≤ 8)
    (hj : J ≠ 0) (c : K)
    (h₄ : 2*A*derivative B-3*derivative A*B = C J)
    (h₃ : D*derivative B+2*A*derivative H-3*derivative D*B-2*derivative A*H = -2*C c*C J)
    (h₂ : 2*A*derivative I-derivative A*I-3*derivative F*B+D*derivative H-
      2*derivative D*H = C J*(C c^2-2*X)+C e) : False := by
  obtain ⟨s,rfl⟩ := Quartic.half c
  obtain ⟨r,hr⟩ : ∃ r, e = 2*J*r := ⟨e/(2*J),(mul_div_cancel₀ _ (by simp [hj])).symm⟩
  rw [map_mul,map_ofNat] at h₃
  rw [hr,map_mul,map_mul,map_ofNat,map_mul,map_ofNat] at h₂
  let L := X+C (s^2-r)
  apply Quartic.Upper.impossible (A := A) (B := B) (J := J) (L := L)
    (D := D+2*C s*A) (F := F+C s*D+C s^2*A) (H := H+3*C s*B)
    (I := I+2*C s*H+3*C s^2*B)
  refine ⟨⟨ha,hb,?_,natDegree_X_add_C _,hj,h₄,?_,?_⟩,?_⟩
  · refine natDegree_add_le_of_degree_le hd ?_
    rw [← map_ofNat (C (R := K)) 2,← map_mul]
    exact (natDegree_C_mul_le _ _).trans ha.le
  · norm_num [derivative_mul]
    linear_combination h₃ + 4*C s*h₄
  · norm_num [L,derivative_mul,derivative_pow,map_ofNat]
    linear_combination h₂ + 3*C s*h₃ + 6*C s^2*h₄
  rw [show Quartic.disc A (D+2*C s*A) (F+C s*D+C s^2*A) = Quartic.disc A D F by
    unfold Quartic.disc;ring]
  exact hdisc

set_option maxHeartbeats 1000000 in
theorem terminal (hp : Box P Q 0 7) (ha : Box A B 1 11)
    (hd : (Quartic.disc (coeffX P 2) (coeffX P 1) (border P)).natDegree ≤ 8)
    (hj : J ≠ 0) (he : jac P A = q.quartic J c s t) : False := by
  have hs : ∀ i : ℕ, 3 < i → coeffX A i = 0 := fun _ hi => ha.first.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => hp.first.coeffX_zero (by omega)
  obtain ⟨h₄,h₃,h₂⟩ := q.quad_rows J c s t
  rw [← he] at h₄ h₃ h₂
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₄ h₃ h₂
  norm_num only [hs,ht,coeffX_zero,Nat.cast_zero,Nat.cast_ofNat,Nat.reduceSub,Nat.reduceAdd,
    map_zero] at h₄ h₃ h₂
  apply shifted (A := coeffX P 2) (B := coeffX A 3) (D := coeffX P 1)
    (H := coeffX A 2) (F := border P) (I := coeffX A 1) (e := c) hp.top ha.top
    (coeff_bound hp.high 1) hd hj q.drift
  · linear_combination h₄
  · linear_combination h₃
  linear_combination h₂

end Atlas

end J2.TwinFour
