module

public import J2.ThreeEightyFour.AtlasDegree
import J2.Univariate.Orders

/-! # The unique leading horizontal row of the norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

def spike (d : K) := X^3*(X-C d)

def tailFour (d : K) : K[X] :=
  128*X^4 - (64*C d*X^3+16*C d^2*X^2+8*C d^3*X+5*C d^4)

def normTen (d : K) : K[X] := X^4*(X-C d)^2*tailFour d

theorem spike_ne (d : K) : spike d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)

theorem spike_degree (d : K) : (spike d).natDegree = 4 := by
  rw [spike,natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _),
    natDegree_X_pow,natDegree_X_sub_C]

theorem spike_order (hd : d ≠ 0) : (spike d).rootMultiplicity d = 1 := by
  classical
  rw [spike,rootMultiplicity_mul (spike_ne _),rootMultiplicity_eq_zero (by simp [hd]),
    zero_add,rootMultiplicity_X_sub_C,ite_eq_left rfl]

theorem normTen_eq (d : K) :
    8*spike d^2*derivative (normTen d) - 10*normTen d*derivative (spike d^2) =
      C (-140*d^5)*spike d^3 := by
  simp only [normTen,tailFour,spike,map_sub,map_add,derivative_mul,derivative_pow,
    derivative_X,derivative_C,derivative_ofNat,map_mul,map_neg,map_pow,map_ofNat,map_natCast]
  norm_num
  ring

variable [CharZero K]

theorem tailFour_degree (d : K) : (tailFour d).natDegree = 4 := by
  have ht : (64*C d*X^3+16*C d^2*X^2+8*C d^3*X+5*C d^4).natDegree ≤ 3 := by
    compute_degree!
  have hl : (128*X^4 : K[X]).natDegree = 4 := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    norm_num
  exact (natDegree_sub_eq_left_of_natDegree_lt (ht.trans_lt (by omega))).trans hl

theorem normTen_degree (d : K) : (normTen d).natDegree = 10 := by
  have ht : tailFour d ≠ 0 := fun h => by
    have ht := tailFour_degree d
    rw [h,natDegree_zero] at ht
    contradiction
  rw [normTen,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (pow_ne_zero _ (X_sub_C_ne_zero _))) ht,tailFour_degree,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow,natDegree_pow,natDegree_X_sub_C]

theorem spike_unique (hd : d ≠ 0) (h : RowRel 8 10 (spike d^2) f) : f = 0 := by
  by_contra hn
  have ho := h.orders (by decide) (pow_ne_zero _ (spike_ne _)) hn
    (by rw [natDegree_pow,spike_degree]; decide) d
  rw [order_pow (spike_ne _),spike_order hd] at ho
  omega

theorem spike_solution (hd : d ≠ 0) (he : e ≠ 0)
    (h : 8*spike d^2*derivative g - 10*g*derivative (spike d^2) = C e*spike d^3) :
    ∃ t : K, t ≠ 0 ∧ g = C t*normTen d := by
  have hn : -140*d^5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hd)
  refine ⟨e/(-140*d^5),div_ne_zero he hn,sub_eq_zero.mp (spike_unique hd ?_)⟩
  have hh := normTen_eq d
  have hm : C (e/(-140*d^5))*C (-140*d^5) = C e := by
    rw [← map_mul,div_mul_cancel₀ _ hn]
  unfold RowRel
  rw [map_sub,derivative_C_mul]
  norm_num only [Int.cast_ofNat]
  linear_combination h - C (e/(-140*d^5))*hh - spike d^3*hm

end J2.ThreeEightyFour.Atlas
