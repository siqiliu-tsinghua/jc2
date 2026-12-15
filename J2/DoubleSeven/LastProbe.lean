module

public import J2.DoubleSeven.Tests

/-! # The extra third-order test with the square of the cubic -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight
variable {a j r' s' e : K} {p : K[X]} {i m n : ℕ}
    {P Q Z W : Plane K} {J α : K} {f : K[X]}

namespace Extra

theorem Pattern.product_square (g : Pattern F G H a c d h R U l S V q t)
    (u v w : K) (B : K[X]) :
    B*cubic c u v w^2*line₃ a c F G H 5 =
      C (a^3)*(B*block c u v w^2*third c d h R U l S V q t
        -span K^2*(2*(B*block c u v w^2*quad c d h R U l))
        +span K^4*(3*(B*block c u v w^2*middle c d h))
        -span K^6*(4*(B*block c u v w^2))) := by
  have he : line₃ a c F G H 5 = axisTerm c^2*(axisTerm c^3*H-5*C a*span K^2*(axisTerm c^2*G)+
      10*C a^2*span K^4*(axisTerm c*F)-10*C a^3*span K^6) := by
    norm_num [line₃,jet,Nat.choose,axisTerm]
    ring
  rw [he,g.product,g.product₂,g.product₃,block,map_pow]
  ring

def observe (z B F G H : K[X]) := rho 7 (z*B^2*H)-2*rho 5 (z*B^2*G)+
  3*rho 3 (z*B^2*F)-4*rho 1 (z*B^2)

variable [CharZero K] [IsAlgClosed K] (k : Pair P Q W f J a c (cubic c u v w))
    (z : Clearing P Q Z) (o : Rows Z α F G H)
    (g : Pattern F G H a c d h R U l S V q t)
include k z o

theorem test_square :
    rho 7 (delta c*cubic c u v w^2*line₃ a c F G H 5) = 0 := by
  rw [mul_assoc,← pow_one (delta c)]
  apply translate
  intro j hj
  rw [← mul_assoc]
  exact k.line₃_zero z o (by omega) (by decide)

include g in
theorem observe_zero :
    observe (delta c) (block c u v w) (middle c d h) (quad c d h R U l)
      (third c d h R U l S V q t) = 0 := by
  have h₀ := test_square k z o
  rw [g.product_square,rho_C,map_sub,map_add,map_sub,rho_shift _ 2 5,rho_shift _ 4 3,
    rho_shift _ 6 1,← map_ofNat (C : K →+* K[X]) 2,rho_C,← map_ofNat (C : K →+* K[X]) 3,rho_C,
    ← map_ofNat (C : K →+* K[X]) 4,rho_C] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ k.slope_ne)

end Extra

end J2.DoubleSeven
