module

public import J2.Variation.Shape

/-! # Coefficient recurrences along each diagonal of the terminal chart -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


variable {D B : Plane K}

def line (P : Plane K) (n i : ℕ) := (coeffX P i).coeff (n+i)

structure Rec (P : Plane K) (r a b c d : K) : Prop where
  one (n : ℕ) : line P n 1 = r*(13*n-12)*line P n 0
  two (n : ℕ) : 2*line P n 2 = r*(13*n+3)*line P n 1+a*(12*n-18)*line P n 0
    +b*(n+3)*line P (n+3) 0
  three (n : ℕ) : 3*line P n 3 = r*(13*n+18)*line P n 2+a*(12*n-3)*line P n 1
    +b*(n+4)*line P (n+3) 1+c*(11*n-24)*line P n 0+d*(11*n+27)*line P (n+3) 0

private def push (p : K[X]) (m : ℕ) (r a b : K) :=
  C r*(X^m*(C a*GD.radial p-C b*p))

private theorem push_coeff (p : K[X]) (n m : ℕ) (r a b : K) :
    (push p m r a b).coeff (n+m) = r*(a*n-b)*p.coeff n := by
  rw [push,coeff_C_mul,coeff_X_pow_mul,coeff_sub,coeff_C_mul,coeff_C_mul,GD.radial_coeff]
  ring

theorem field_rec {r a b c d : K} (h : FieldEq P D B) (hd : Shape D B r a b c d) :
    Rec P r a b c d := by
  constructor
  · intro n
    have hp : coeffX P 1 = push (border P) 1 r 13 12 := by
      have he := h.slices 1
      norm_num [Finset.sum_range_succ,coeffX_zero,h.d0,h.b0,hd.d1,hd.b1,map_ofNat] at he
      rw [he]
      norm_num [push,GD.radial,map_ofNat]
      ring
    simp only [line,hp,push_coeff,Nat.add_zero,coeffX_zero]
  · intro n
    have hp : C (2:K)*coeffX P 2 =
        push (coeffX P 1) 1 r 13 10 + push (border P) 2 a 12 18 +
        C b*derivative (border P) := by
      have he := h.slices 2
      norm_num [Finset.sum_range_succ,coeffX_zero,h.d0,h.b0,hd.d1,hd.b1,
        hd.d2,hd.b2,map_ofNat] at he
      norm_num [push,GD.radial,map_ofNat]
      linear_combination he
    have ht := congrArg (fun p : K[X] => p.coeff (n+2)) hp
    rw [coeff_C_mul,coeff_add,coeff_add,push_coeff _ (n+1),push_coeff,
      coeff_C_mul,coeff_derivative] at ht
    simp only [line,Nat.add_zero,coeffX_zero]
    push_cast at ht
    linear_combination ht
  · intro n
    have hp : C (3:K)*coeffX P 3 =
        push (coeffX P 2) 1 r 13 8+push (coeffX P 1) 2 a 12 15+
        C b*derivative (coeffX P 1)+push (border P) 3 c 11 24+push (border P) 0 d 11 6 := by
      have he := h.slices 3
      norm_num [Finset.sum_range_succ,coeffX_zero,h.d0,h.b0,hd.d1,hd.b1,
        hd.d2,hd.b2,hd.d3,hd.b3,map_ofNat] at he
      norm_num [push,GD.radial,map_ofNat]
      linear_combination he
    have ht := congrArg (fun p : K[X] => p.coeff (n+3)) hp
    rw [coeff_C_mul,coeff_add,coeff_add,coeff_add,coeff_add,push_coeff _ (n+2),
      push_coeff _ (n+1),coeff_C_mul,coeff_derivative,push_coeff,push_coeff _ (n+3) 0] at ht
    simp only [line,Nat.add_zero,coeffX_zero]
    push_cast at ht
    linear_combination ht

theorem Data.recursions [CharZero K] (h : Data P D B) : ∃ r a b c d, Rec P r a b c d := by
  obtain ⟨r,a,b,c,d,hs⟩ := h.shape
  exact ⟨r,a,b,c,d,field_rec h.toFieldEq hs⟩

end J2.Variation
