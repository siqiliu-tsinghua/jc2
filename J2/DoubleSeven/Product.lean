module

public import J2.DoubleSeven.Pattern

/-! # Factoring the cubic probes before taking residues -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight
variable {a j r' s' e : K} {p : K[X]} {i m n : ℕ}

namespace Extra

variable (g : Pattern F G H a c d h R U l S V q t)
include g

theorem Pattern.product :
    axisTerm c*F = C a * (middle c d h + span K^2) := by
  rw [g.one]
  simp only [axisTerm,middle,first,delta,span,map_mul,map_sub,map_one]
  ring

theorem Pattern.product₂ :
    axisTerm c^2*G = C a^2 * (quad c d h R U l + 2*span K^2*middle c d h + span K^4) := by
  rw [g.two,mul_add,← mul_pow,g.product,quad]
  ring

theorem Pattern.product₃ :
    axisTerm c^3*H = C a^3 * (third c d h R U l S V q t +
      3*span K^2*quad c d h R U l + 3*span K^4*middle c d h + span K^6) := by
  have he : axisTerm c^3*H = 3*(axisTerm c*F)*(axisTerm c^2*G)-2*(axisTerm c*F)^3+
      axisTerm c^3*C a^3*base₃ S V q t := by rw [g.three]; ring
  rw [he,g.product,g.product₂,third,quad,base₃]
  ring

theorem Pattern.factor₁ (u v w : K) :
    cubic c u v w*line₁ a c F 2 =
      C a*(block c u v w*middle c d h-span K^2*block c u v w) := by
  have he : line₁ a c F 2 =
      axisTerm c*(axisTerm c*F-2*C a*span K^2) := by
    norm_num [line₁,jet,Nat.choose,axisTerm]
    ring
  rw [he,g.product,block]
  ring

theorem Pattern.factor₂ (u v w : K) (B : K[X]) :
    B*cubic c u v w*line₂ a c F G 3 =
      C (a^2)*(B*block c u v w*quad c d h R U l-span K^2*(B*block c u v w*middle c d h)
        +span K^4*(B*block c u v w)) := by
  have he : line₂ a c F G 3 = axisTerm c*(axisTerm c^2*G-
      3*C a*span K^2*(axisTerm c*F)+3*C a^2*span K^4) := by
    norm_num [line₂,jet,Nat.choose,axisTerm]
    ring
  rw [he,g.product,g.product₂,block,map_pow]
  ring

theorem Pattern.square (u v w : K) :
    cubic c u v w^2*line₂ a c F G 4 =
      C (a^2)*(block c u v w^2*quad c d h R U l-span K^2*(2*(block c u v w^2*middle c d h))
        +span K^4*(3*block c u v w^2)) := by
  have he : line₂ a c F G 4 = axisTerm c^2*(axisTerm c^2*G-
      4*C a*span K^2*(axisTerm c*F)+6*C a^2*span K^4) := by
    norm_num [line₂,jet,Nat.choose,axisTerm]
    ring
  rw [he,g.product,g.product₂,block,map_pow]
  ring

theorem Pattern.factor₃ (u v w : K) (B : K[X]) :
    B*cubic c u v w*line₃ a c F G H 4 =
      C (a^3)*(B*block c u v w*third c d h R U l S V q t
        -span K^2*(B*block c u v w*quad c d h R U l)
        +span K^4*(B*block c u v w*middle c d h)-span K^6*(B*block c u v w)) := by
  have he : line₃ a c F G H 4 = axisTerm c*(axisTerm c^3*H-4*C a*span K^2*(axisTerm c^2*G)+
      6*C a^2*span K^4*(axisTerm c*F)-4*C a^3*span K^6) := by
    norm_num [line₃,jet,Nat.choose,axisTerm]
    ring
  rw [he,g.product,g.product₂,g.product₃,block,map_pow]
  ring

end Extra

end J2.DoubleSeven
