module

public import J2.ThreeEightyFour.QuinticLift
import J2.Local.Improve
import J2.Approx.Nonzero

/-! # Two harmless changes of the outputs before taking the odd rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [CharZero K] [IsAlgClosed K]

private theorem unchanged (P Q : Plane K) (a c : K) :
    localJac 40 48 (P-MvPolynomial.C c*(x K^40*1)) (Q-MvPolynomial.C a*(x K^8*P)) =
      localJac 40 48 P Q := by
  have ht := localJac_cancel (E := 40) (F := 48) (T := 48) (s := 1) (r := 1)
    (by decide) (by decide) a P Q
  norm_num at ht
  have hx (V : Plane K) : localJac 48 40 V (x K^40*1) = 0 := by
    rw [show 40 = ((40:ℤ)-0).toNat by decide,localJac_pad (by decide : (0:ℤ) ≤ 40)]
    simp [localJac,radial]
  rw [localJac_swap,localJac_sub,localJac_C_mul,hx,mul_zero,sub_zero,← localJac_swap,ht]

theorem Parent.balance (h : Parent P Q f J) :
    ∃ U V, Parent U V f J ∧ entry U 40 0 = 0 ∧ entry V 8 25 = 0 := by
  let c := entry P 40 0
  let a := entry Q 8 25 / entry P 0 25
  have hn : entry P 0 25 ≠ 0 := MvPolynomial.mem_support_iff.mp h.start.mem
  have hf : Face 5 6 8 7 8 (P-MvPolynomial.C c*(x K^40*1)) (Q-MvPolynomial.C a*(x K^8*P)) f J :=
    ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,by simp [h.first],
      by simp [h.second],h.jn,(unchanged P Q a c).trans h.equation⟩
  refine ⟨_,_,⟨hf,h.lp.sub ?_,h.lq.sub ?_,h.hp.sub ?_,h.hq.sub ?_,h.origin,h.light⟩,?_,?_⟩
  · rw [mul_one]
    exact (((bound_x K _).pow 40).C_mul c).mono (by norm_num)
  · exact ((((bound_x K _).pow 8).mul h.lp).C_mul a).mono (by norm_num)
  · rw [mul_one]
    exact (((bound_x K _).pow 40).C_mul c).mono (by rw [inward_zero]; norm_num)
  · exact ((((bound_x K _).pow 8).mul h.hp).C_mul a).mono (by rw [inward_zero]; norm_num)
  · rw [entry_sub,entry_scale,entry_row]
    simp [c]
  · rw [entry_sub,entry_scale,entry_row,border_coeff]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm

end J2.ThreeEightyFour.Quintic
