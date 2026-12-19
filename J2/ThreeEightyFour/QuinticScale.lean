module

public import J2.ThreeEightyFour.QuinticTaylor

/-! # Rescaling and the first two mixed gaps -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K]
section
omit [CharZero K]
variable {Z : K[X]}

theorem stretch_agree {q : ℕ} (z : K) (h : Agree q f G) :
    Agree q (f.comp (C z*X)) (G.comp (C z*X)) := by
  apply Agree.of_coeff
  intro i hi
  rw [comp_C_mul_X_coeff,comp_C_mul_X_coeff,h.coeff hi]

theorem Window.stretch (h : Window f G Z) (hz : z ≠ 0) :
    Window (f.comp (C z*X)) (G.comp (C z*X)) (Z.comp (C z*X)) := by
  have hn : (C z*X).natDegree = 1 := by simp [hz]
  refine ⟨by rw [natDegree_comp,hn,mul_one,h.left],by rw [natDegree_comp,hn,mul_one,h.right],
    by rw [natDegree_comp,hn,mul_one]; exact h.bound,
    by simp [h.unit],by simp [h.four],by simp [h.five],
    by rw [← pow_comp,comp_C_mul_X_coeff,h.seven,zero_mul],
    by rw [← pow_comp,comp_C_mul_X_coeff,h.ten,zero_mul],?_,?_,?_⟩
  · have he := comp_C_mul_X_coeff (p := C (5:K)*Z^4-C (4:K)*Z^5) (r := z) (n := 13)
    rw [sub_comp,mul_comp,mul_comp,C_comp,C_comp,pow_comp,pow_comp,h.thirteen,zero_mul] at he
    exact he
  · simpa only [pow_comp] using stretch_agree z h.head
  · simpa only [sub_comp,mul_comp,C_comp,pow_comp] using stretch_agree z h.tail

private theorem convolution (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k)]

end
variable {Z : K[X]}

theorem Window.seventh (h : Window f G Z) :
    Z.coeff 7 = -(Z.coeff 1)*Z.coeff 6 := by
  have he := h.seven
  rw [sq,convolution] at he
  norm_num [Finset.sum_range_succ,h.unit,h.four,h.five] at he
  linear_combination he/2

set_option maxHeartbeats 1200000 in
theorem Window.tenth (h : Window f G Z) :
    Z.coeff 10 = -(Z.coeff 2)^2*Z.coeff 6 + 2*Z.coeff 2*Z.coeff 6*(Z.coeff 1)^2 -
      2*Z.coeff 2*Z.coeff 8 - Z.coeff 8*(Z.coeff 1)^2 - 2*Z.coeff 9*Z.coeff 1 := by
  have he := h.ten
  rw [pow_succ,sq] at he
  norm_num [convolution,Finset.sum_range_succ,h.unit,h.four,h.five,h.seventh] at he
  linear_combination he/3

end J2.ThreeEightyFour.Quintic
