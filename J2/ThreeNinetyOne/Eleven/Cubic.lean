module

public import J2.ThreeNinetyOne.Eleven.Binary

/-! # A cubic perturbation of a triple point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def cubic (p q : K) := L (1:K)^3+C p*L 1*X^2+C q*X^3

def size (a : ℕ × ℕ) := 2*a.1+3*a.2

def triangle (i : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (i/2+1)) ×ˢ (Finset.range (i/3+1))).filter (fun a => size a ≤ i)

theorem mem_triangle (a : ℕ × ℕ) : a ∈ triangle i ↔ size a ≤ i := by
  rw [triangle,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
  unfold size
  constructor
  · exact And.right
  intro h
  exact ⟨⟨by omega,by omega⟩,h⟩

def entry (n i : ℕ) (a : ℕ × ℕ) :=
  binom n a.2 * binom (n-a.2) a.1 * binom (3*n-size a) (i-size a)

theorem cubic_coeff (p q : K) (hi : i/2 ≤ n) :
    (cubic p q^n).coeff i = ∑ a ∈ triangle i, (entry n i a:K)*p^a.1*q^a.2 := by
  let A := L (1:K)
  let U (a : ℕ × ℕ) := (C q*X^3)^a.2*((C p*A*X^2)^a.1*(A^3)^(n-a.2-a.1)*
    ((n-a.2).choose a.1 : K[X]))*(n.choose a.2:K[X])
  have hu : cubic p q^n =
      ∑ a ∈ (Finset.range (n+1)) ×ˢ (Finset.range (n+1)), U a := by
    change (A^3+C p*A*X^2+C q*X^3)^n = _
    rw [add_comm,add_comm (A^3),add_pow,Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro j hj
    rw [add_pow,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_subset (Finset.range_mono (show n-j+1 ≤ n+1 from Nat.succ_le_succ (Nat.sub_le n j)))
    intro k _ hk
    rw [Finset.mem_range] at hk
    simp only [Nat.choose_eq_zero_of_lt (show n-j < k by omega),Nat.cast_zero,
      mul_zero,zero_mul]
  have ht (a : ℕ × ℕ) (ha : a.1+a.2 ≤ n) :
      U a = C ((n.choose a.2:K)*((n-a.2).choose a.1:K)*p^a.1*q^a.2)*
        A^(3*n-size a)*X^(size a) := by
    rw [show 3*n-size a = a.1+3*(n-a.2-a.1) by unfold size; omega,
      pow_add,pow_mul,show size a = 2*a.1+3*a.2 from rfl,pow_add,pow_mul,pow_mul]
    simp only [U,mul_pow,map_mul,map_pow,map_natCast]
    ring
  rw [hu,finsetSum_coeff,← Finset.sum_subset (s₁ := triangle i)
      (f := fun a => (U a).coeff i) (by
        intro a ha
        rw [mem_triangle,size] at ha
        rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
        omega) (by
        intro a hmem ha
        simp only [Finset.mem_product,Finset.mem_range] at hmem
        rw [mem_triangle] at ha
        by_cases hal : a.1+a.2 ≤ n
        · rw [ht _ hal,coeff_mul_X_pow',ite_eq_right ha]
        simp only [U,Nat.choose_eq_zero_of_lt (show n-a.2 < a.1 by omega),Nat.cast_zero,mul_zero,zero_mul,coeff_zero])]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mem_triangle] at ha
  rw [ht _ (by unfold size at ha; omega),coeff_mul_X_pow',ite_eq_left ha,coeff_C_mul,
    show A = L (1:K) from rfl,lin_coeff,one_pow,entry,binom_eq,binom_eq,binom_eq,
    Nat.cast_mul,Nat.cast_mul]
  ring

theorem red_cubic (hp : Red O p 0) (hq : Red O q 0) :
    RedPoly O (cubic p q) (L 1^3) := by
  have hl := red_line (Red.one O)
  have hu := (((hl.pow 3).add ((hp.const.mul hl).mul ((RedPoly.var O).pow 2)))).add
    (hq.const.mul ((RedPoly.var O).pow 3))
  simpa only [cubic,map_zero,zero_mul,add_zero] using hu

end DoublePlus

end J2.ThreeNinetyOne.Eleven
