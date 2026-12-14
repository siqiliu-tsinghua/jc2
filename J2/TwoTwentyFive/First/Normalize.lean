module

public import J2.TwoTwentyFive.First.Input
public import J2.GD.Light

/-! # Removing the free fourth and fifth layer terms before lifting -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open MvPolynomial Fold Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J z : K} {n m k : ℕ}

open Polynomial in
theorem base (h : border P = Polynomial.X^m*(Polynomial.X+Polynomial.C z)^n) : entry P 0 m = z^n := by
  rw [entry,← border_coeff,h,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  simp [coeff_X_add_C_pow]

variable (h : Frame P Q z J)
include h

theorem Frame.remove (a b : K) :
    Frame (P-C a*x K^25) (Q-C b*(x K^20*P)) z J := by
  refine ⟨h.zn,h.jn,by simp [h.p],by simp [h.q],h.left.sub ?_,h.right.sub ?_,
    h.low.sub ?_,h.high.sub ?_,?_⟩
  · exact (((bound_x _ _).pow 25).C_mul a).mono (by decide)
  · exact ((((bound_x _ _).pow 20).mul h.left).C_mul b).mono (by decide)
  · exact (((bound_x _ _).pow 25).C_mul a).mono (by decide)
  · exact ((((bound_x _ _).pow 20).mul h.low).C_mul b).mono (by decide)
  · have hh (V : Plane K) : localJac 45 25 V (x K^25) = 0 := by
      have hx : radial 25 (x K^25) = 0 := by
        rw [radial,scaled_diff_pow,pderiv_X_self,mul_one]
        norm_num
      rw [localJac,hx,pderiv_pow,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
      ring
    have he : localJac 25 45 P (x K^20*P) = 0 := by
      have ht := localJac_pad (show (25:ℤ) ≤ 45 by decide) 25 P P
      rw [show localJac 25 25 P P = 0 by unfold localJac; ring,mul_zero] at ht
      exact ht
    rw [localJac_swap,localJac_sub,localJac_C_mul,hh,mul_zero,sub_zero,localJac_swap,
      neg_neg,localJac_sub,localJac_C_mul,he,mul_zero,sub_zero,h.source]

theorem Frame.normalize : ∃ U V, Frame U V z J ∧ entry U 25 0 = 0 ∧ entry V 20 20 = 0 := by
  refine ⟨_,_,h.remove (entry P 25 0) (entry Q 20 20/z^5),?_,?_⟩
  · have hh := entry_xy (K := K) 25 0 25 0
    simp only [pow_zero,mul_one,ite_true,and_self] at hh
    rw [entry_sub,entry_scale,hh,mul_one,sub_self]
  · rw [entry_sub,entry_scale,entry_pad P 0 20 20,base h.p,
      div_mul_cancel₀ _ (pow_ne_zero _ h.zn),sub_self]

theorem Frame.sixth [CharZero K] : read 20 P 1 6 ≠ 0 := by
  rw [(show At 20 1 6 0 21 by constructor <;> decide).read_eq,
    entry,← border_coeff,h.p,Polynomial.coeff_X_pow_mul',ite_eq_left (by decide),
    Polynomial.coeff_X_add_C_pow]
  norm_num [Nat.choose,h.zn]

theorem Frame.lift [CharZero K] [IsAlgClosed K] (hn : 0 < n) (ht : n ≤ 4) :
    ∃ S, border S = Polynomial.X^(4*n+4)*(Polynomial.X+Polynomial.C z)^n ∧
      Level (dir 1 1) S (4*n+4+n) ∧ Lower (4*n+4) S ∧
      x K^(5*n+5) ∣ y K^36*Q^n-S^9 := by
  have hp := Approx.fold_starts (e := 9) h.q h.zn
  have hj : localJac 45 25 (center (-z) Q) (center (-z) P) = C (-J)*x K^66 := by
    rw [localJac_swap,center,localJac_subst_y,h.source]
    simp [x,y]
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 45) (F := 25) (c := 4) hp
    (by decide) (by decide) hj (neg_ne_zero.mpr h.jn) (by decide +kernel)
  exact Approx.fold (e := 9) (by decide) h.zn hn ht rfl h.q h.right h.high path hs hb

end J2.TwoTwentyFive.Full
