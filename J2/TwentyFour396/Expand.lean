module

public import J2.TwentyFour396.Units

/-! # Aggregate the three unit identities along the diagonals of the Jacobian -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {f g : K[X]} {k : K}

theorem Corner.initial (c : Corner f g k) : entry 0 0 f g = C (2*k)*X^16 := by
  rw [entry,map_mul,map_ofNat,Nat.cast_zero]
  linear_combination 2*c.eqn

theorem linear_sub (n : ℕ) (f g p q u v : K[X]) :
    linear n f g (p-u) (q-v) = linear n f g p q - linear n f g u v := by
  simp only [linear,entry,GD.radial,map_sub]
  ring

theorem entry_add_left (i j : ℕ) (p u q : K[X]) :
    entry i j (p+u) q = entry i j p q + entry i j u q := by
  simp only [entry,GD.radial,map_add]
  ring

theorem entry_add_right (i j : ℕ) (p q v : K[X]) :
    entry i j p (q+v) = entry i j p q + entry i j p v := by
  simp only [entry,GD.radial,map_add]
  ring

namespace Units3
variable [CharZero K] {s : Units3 K}

theorem one (hs : s.Normal) (c : Corner f g k) :
    linear 1 f g (weight (s.e1 3) f) (weight (s.e1 4) g) = C (2*k)*X^16 := by
  suffices linear 1 f g (weight (s.e1 3) f) (weight (s.e1 4) g) =
      weight s.t1 (entry 0 0 f g) by
    rw [this,c.initial,weight_monomial,Nat.cast_ofNat,hs.first,one_mul]
  ext l
  simp only [linear,coeff_add,entry_coeff,weight_coeff,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  push_cast
  linear_combination f.coeff i*g.coeff j*s.product1 i j

theorem two (hs : s.Normal) (c : Corner f g k) :
    linear 2 f g (weight (s.e2 3) f) (weight (s.e2 4) g) +
      entry 1 1 (weight (s.e1 3) f) (weight (s.e1 4) g) = 0 := by
  suffices linear 2 f g (weight (s.e2 3) f) (weight (s.e2 4) g) +
      entry 1 1 (weight (s.e1 3) f) (weight (s.e1 4) g) =
        weight s.t2 (entry 0 0 f g) by
    rw [this,c.initial,weight_monomial,Nat.cast_ofNat,hs.second,zero_mul,map_zero,zero_mul]
  ext l
  simp only [linear,coeff_add,entry_coeff,weight_coeff,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  push_cast
  linear_combination f.coeff i*g.coeff j*s.product2 i j

theorem three (hs : s.Normal) (c : Corner f g k) :
    linear 3 f g (weight (s.e3 3) f) (weight (s.e3 4) g) +
      entry 2 1 (weight (s.e2 3) f) (weight (s.e1 4) g) +
      entry 1 2 (weight (s.e1 3) f) (weight (s.e2 4) g) = 0 := by
  suffices linear 3 f g (weight (s.e3 3) f) (weight (s.e3 4) g) +
      entry 2 1 (weight (s.e2 3) f) (weight (s.e1 4) g) +
      entry 1 2 (weight (s.e1 3) f) (weight (s.e2 4) g) =
        weight s.t3 (entry 0 0 f g) by
    rw [this,c.initial,weight_monomial,Nat.cast_ofNat,hs.third,zero_mul,map_zero,zero_mul]
  ext l
  simp only [linear,coeff_add,entry_coeff,weight_coeff,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  push_cast
  linear_combination f.coeff i*g.coeff j*s.product3 i j

def mix (s : Units3 K) (r i : K) := s.e1 r i+2*s.m1

theorem mixed (s : Units3 K) {p q : K[X]} (he : linear 2 f g p q = 0) :
    linear 3 f g (weight (s.mix 3) p) (weight (s.mix 4) q) +
      entry 2 1 p (weight (s.e1 4) g) + entry 1 2 (weight (s.e1 3) f) q = 0 := by
  have hz : weight s.cross (linear 2 f g p q) = 0 := by
    ext i
    rw [he,weight_coeff,coeff_zero,mul_zero]
  rw [← hz]
  ext l
  simp only [linear,coeff_add,entry_coeff,weight_coeff,Finset.mul_sum,← Finset.sum_add_distrib,mix]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  push_cast
  linear_combination p.coeff i*g.coeff j*s.product21 i j + f.coeff i*q.coeff j*s.product12 i j

end Units3
end J2.TwentyFour396
