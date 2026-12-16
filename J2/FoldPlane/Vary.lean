module

public import J2.FoldPlane.Model

/-! # First variation of both outputs through the seventh row -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}

def step (z : K) := C z*diag K 4

theorem step_dvd (z : K) : x K^4 ∣ step z := dvd_mul_of_dvd_right (diag_dvd K 4) _

theorem cross_step (r s : ℕ) (P Q : Plane K) (z : K) :
    cross r (4+s) P (step z*Q) = step z*cross r s P Q := by
  rw [step,mul_assoc,cross_scale,cross_diag,mul_assoc]

theorem vary (r s : ℕ) (P Q U V : Plane K) (z : K) :
    Agree 7 (cross (4+r) (4+s) (P+step z*U) (Q+step z*V))
      (cross (4+r) (4+s) P Q+step z*(cross r (4+s) U Q+cross (4+r) s P V)) := by
  rw [cross_add,cross_swap,cross_add,cross_swap _ _ Q P,cross_step,cross_swap (4+s) r,
    cross_step (4+r),cross_swap _ _ _ V,cross_add,cross_swap _ _ V P,cross_step]
  rw [Agree,show _ - _ = step z^2*(-cross s r V U) by ring]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow (x K) (by decide : 7 ≤ 4*2)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (step_dvd z) 2)) _

theorem twice (A : Plane K) (z : K) :
    Agree 7 ((A+step z)^2) (A^2+step z*(2*A)) := by
  rw [Agree,show (A+step z)^2-(A^2+step z*(2*A)) = step z^2 by ring]
  exact (pow_dvd_pow _ (by decide : 7 ≤ 4*2)).trans (by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (step_dvd z) 2)

theorem times_three (A : Plane K) (z : K) :
    Agree 7 ((A+step z)^3) (A^3+step z*(3*A^2)) := by
  have hh : x K^7 ∣ step z^2 := (pow_dvd_pow _ (by decide : 7 ≤ 4*2)).trans (by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (step_dvd z) 2)
  rw [Agree,show (A+step z)^3-(A^3+step z*(3*A^2)) =
    step z^2*(3*A+step z) by ring]
  exact dvd_mul_of_dvd_left hh _

variable [CharZero K]

theorem Model.shifted {D' : Plane K} (h : Model P Q A D N)
    (h' : Model U V (A+step z) D' N) (hd : Agree 7 D' D) :
    Agree 7 U (P+step z*(2*A)) ∧ Agree 7 V (Q+step z*(3*A^2)) := by
  constructor
  · rw [h'.first,h.first,add_right_comm]
    exact (twice A z).add hd
  have hh : Agree 7 ((A+step z)*D') (A*D) := by
    have hv : x K^(4+3) ∣ step z*D' := by rw [pow_add]; exact mul_dvd_mul (step_dvd _) h'.low
    rw [add_mul,Agree,add_sub_right_comm]
    exact dvd_add (show x K^7 ∣ A*D'-A*D from (Agree.refl A).mul hd) hv
  apply Agree.cancel_left (R := 2) _ (by rw [map_ofNat]; norm_num)
  rw [mul_add,h.second,h'.second,mul_assoc (3:Plane K),mul_assoc (3:Plane K) A,
    show 2*A^3+3*(A*D)+N+2*(step z*(3*A^2)) = 2*(A^3+step z*(3*A^2))+3*(A*D)+N by ring]
  exact (((Agree.refl _).mul (times_three A z)).add ((Agree.refl _).mul hh)).add (.refl _)

end J2.FoldPlane
