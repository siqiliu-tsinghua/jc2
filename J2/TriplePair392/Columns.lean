module

public import J2.TriplePair392.Basis

/-! # Triangular supports from the two root orders -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

def east (m : ℕ) (j : ℤ) := ((↑m:ℤ)+j).toNat / 2
def west (m : ℕ) (j : ℤ) := ((↑m:ℤ)-j).toNat / 2

def Fits (m : ℕ) (j : ℤ) : Prop :=
  east m j + west m j = m ∧ (east m j:ℤ) - west m j = j

def W (K : Type*) [Field K] (m : ℕ) (j : ℤ) := star K (east m j) (west m j)

def indices (m n : ℕ) : List ℤ :=
  (List.range (m+1-2*n)).map fun k => (2:ℤ)*(n+k:ℕ) - m

def sites (e : ℕ) : List Site :=
  (List.range (e*2+1)).reverse.flatMap fun i =>
    (indices (e*4+i) (low e i)).map fun j => (i,j)

theorem sites5 : sites 5 = grid10 := by decide +kernel
theorem sites7 : sites 7 = grid14 := by decide +kernel

theorem fits_site {s : Site} (h : s ∈ sites e) : Fits (e*4+s.1) s.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  rw [List.mem_range] at hk
  simp only [Fits,east,west]
  omega

theorem range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

variable [CharZero K]

theorem column (hf : f.natDegree ≤ m) (hd : quad K^n ∣ f) :
    ∃ p : ℤ → K, f = ((indices m n).map fun j => C (p j)*W K m j).sum := by
  by_cases hz : f = 0
  · refine ⟨fun _ => 0,?_⟩
    simp [hz]
  obtain ⟨g,rfl⟩ := hd
  rw [natDegree_mul (mul_ne_zero_iff.mp hz).1 (mul_ne_zero_iff.mp hz).2,natDegree_pow,
    quad_degree] at hf
  obtain ⟨q,hq⟩ := expand_star (f := g) (n := m-2*n) (by omega)
  refine ⟨fun j => q (east m j - n),?_⟩
  rw [indices,List.map_map,range_sum,show m+1-2*n = m-2*n+1 by omega,hq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  simp only [Function.comp_def,W]
  rw [show east m (2*↑(n+i:ℕ) - m) = n+i by unfold east; omega,
    show west m (2*↑(n+i:ℕ) - m) = n+(m-2*n-i) by unfold west; omega,
    Nat.add_sub_cancel_left,← star_mul,star_diag]
  ring

end J2.TriplePair392
