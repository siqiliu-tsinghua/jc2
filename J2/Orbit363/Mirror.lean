module

public import J2.Orbit363.Diagonal

/-! # The mirrored cubic tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



def mirror (b c d : K) : Plane K :=
  y K^2*(y K+MvPolynomial.C b)+x K^4*(MvPolynomial.C c*y K+MvPolynomial.C d)

theorem mirrored (a b c : K) :
    Level (dir 1 3) (cubic a b c) 3 ∧ invert 3 3 (cubic a b c) = mirror a b c := by
  let h := bound_x K (dir 1 3)
  let g := bound_y K (dir 1 3)
  refine ⟨?_,?_⟩
  · exact (((g.pow 3).add ((((h.pow 3).mul (g.pow 2)).C_mul a).mono (by decide))).add
      ((((h.pow 2).mul g).C_mul b).mono (by decide))).add (((h.pow 5).C_mul c).mono (by decide))
  rw [invert,cubic,map_add,map_add,map_add,show ↑(3:ℕ)*(↑(3:ℕ):ℤ) = ↑(3:ℕ)*dir 1 ↑(3:ℕ) 1 by rfl,
    reindex_ypow,reindex_xy,
    show x K^2*y K = x K^2*y K^1 by simp,reindex_xy,
    show MvPolynomial.C c*x K^5 = MvPolynomial.C c*(x K^5*y K^0) by simp,reindex_xy]
  norm_num [mirror]
  ring

theorem straight (a : K) :
    Level (dir 1 1) (cubic 0 a 0) 3 ∧ invert 1 3 (cubic 0 a 0) = vertical (X^3+C a*X) := by
  let h := bound_x K (dir 1 1)
  let g := bound_y K (dir 1 1)
  simp only [cubic,map_zero,zero_mul,add_zero]
  refine ⟨(g.pow 3).add ((((h.pow 2).mul g).C_mul a).mono (by decide)),?_⟩
  rw [invert,map_add,show ↑(3:ℕ)*(↑(1:ℕ):ℤ) = ↑(3:ℕ)*dir 1 ↑(1:ℕ) 1 by rfl,
    reindex_ypow,show x K^2*y K = x K^2*y K^1 by simp,reindex_xy]
  norm_num

theorem mirror_weights (h : Level (dir 1 ↑d) G 3) (k j : ℕ) :
    Level (dir 1 ↑d) (y K^k*G^j) (k+j*3) ∧
    invert d (k+j*3) (y K^k*G^j) = y K^k*invert d 3 G^j := by
  have eq : ↑(k+j*3:ℕ)*(d:ℤ) = k*dir 1 ↑d 1+j*(↑(3:ℕ)*(d:ℤ)) := by
    rw [dir_one,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  have hh : Bound (dir 1 ↑d) G (↑(3:ℕ)*(d:ℤ)) := h
  constructor
  · unfold Level
    rw [dir_one,eq]
    exact ((bound_y K _).pow k).mul (hh.pow j)
  rw [invert,eq,((bound_y K _).pow k).reindex_mul (hh.pow j),reindex_ypow,hh.reindex_pow]
  rfl

end J2.Orbit363
