module

public import J2.FourHundred.FifteenThreeNegative

/-! # Finite coefficient convolution for the six binomial terms -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

def raw (A B D E F : K[X]) : ℕ → K[X]
  | 2 => A
  | 3 => B
  | 4 => D
  | 5 => E
  | 6 => F
  | _ => 0

def Powers (A B D E F : K[X]) : ℕ → ℕ → K[X]
  | 0, i => if i = 0 then 1 else 0
  | n+1, i => if i < 2*(n+1) then 0 else
      ∑ k ∈ Finset.range (i+1), raw A B D E F k*Powers A B D E F n (i-k)

structure Input (U : Plane K) (A B D E F : K[X]) : Prop where
  read : ∀ i, coeffX (U-1) i = raw A B D E F i
  pad : x K^2 ∣ U-1

variable {A B D E F τ h s r c : K[X]}

theorem one_coeff (K : Type*) [Field K] (i : ℕ) :
    coeffX (1:Plane K) i = if i = 0 then 1 else 0 := by
  simpa using coeffX_vertical (1:K[X]) i

theorem System.input (w : System P Q J) (e : Sextic P τ h s r c) :
    Input (back 6 P) (3*τ) h (3*τ^2+s) (h*τ+r) (τ^3+s*τ+c) := by
  refine ⟨?_,w.mirror.square⟩
  intro i
  rw [coeffX_sub,one_coeff]
  by_cases hi : 6 < i
  · rw [show coeffX (back 6 P) i = 0 from (back_limit P 6).coeffX_zero (i:=i) (by omega),ite_eq_right (by omega),sub_zero]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ i by omega)
    rw [add_comm 7]
    rfl
  have hd (u v : ℕ) (h : u+v = 6) : coeffX (back 6 P) u = slice P v :=
    back_read w.first.bound h
  interval_cases i <;>
    simp [raw,hd 0 6 rfl,hd 1 5 rfl,hd 2 4 rfl,hd 3 3 rfl,hd 4 2 rfl,hd 5 1 rfl,
      hd 6 0 rfl,w.first.top,w.flat,e.four,e.three,e.two,e.one,e.bottom]

theorem Input.power (h : Input U A B D E F) (n i : ℕ) :
    coeffX ((U-1)^n) i = Powers A B D E F n i := by
  induction n generalizing i with
  | zero => rw [pow_zero,one_coeff,Powers]
  | succ n ih =>
    rw [Powers]
    split
    · rename_i hi
      apply coeffX_vanish _ hi
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd h.pad _
    · rw [pow_succ',coeffX_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [h.read,ih]

def sumSix (k : ℕ) (A B D E F : K[X]) (i : ℕ) : K[X] :=
  ∑ n ∈ Finset.range 7, C (6561*chooseThird K k n)*Powers A B D E F n i

theorem Input.scaled (h : Input U A B D E F) (k i : ℕ) :
    6561*coeffX (partialThird k U 6) i = sumSix k A B D E F i := by
  have ht : 6561*coeffX (1:Plane K) i =
      C (6561*chooseThird K k 0)*Powers A B D E F 0 i := by
    rw [Powers,chooseThird,one_coeff,mul_one,map_ofNat]
  simp only [partialThird,coeffX_add,coeffX_scale,h.power,sumSix,Finset.sum_range_succ,
    Finset.sum_range_zero,mul_add,ht,zero_add]
  simp only [map_mul,map_ofNat,mul_assoc]

theorem Input.part (h : Input U A B D E F) {n i : ℕ} (he : 2*i+j = n) :
    6561*coeffX (part U i) n = X^i*sumSix (5-i) A B D E F j := by
  rw [← he,FifteenThree.part,coeffX_pad,← vertical_X,← map_pow,coeffX_vertical_mul,
    ← h.scaled,mul_left_comm]

end J2.FourHundred.FifteenThree
