module

public import J2.Seven348.Cleared.Base

/-! # The local sevenfold frame with a simple denominator -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Cleared
open Polynomial Poles Residue
open scoped Classical

open TwoTwentyEight (Site weight_dvd)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R Z : Plane K}
    {f M B D E : K[X]} {J z r ε : K} {s : Finset K} {i j k n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Sites.initial (h : Sites P Q R f J s M) (hz : z ∈ s) (hd : border Z = f^k) :
    entry (center z Z) 0 (7*k) = (((derivative (nodes s)).eval z)^7*M.eval z)^k := by
  have hx : coeffX Z 0 = nodes s^(7*k)*M^k := by
    rw [coeffX_zero,hd,h.factor,mul_pow,pow_mul]
  rw [lead hz hx,pow_mul,eval_pow,mul_pow]

omit [CharZero K] [IsAlgClosed K] in
theorem Clearing.shift (c : Clearing P Q Z s n) (z : K) :
    x K^8 ∣ center z (den s*Q)-center z P*center z Z := by
  have he := map_dvd (center z) c.relation
  rw [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul _ P] at he
  exact he

theorem Clearing.low (c : Clearing P Q Z s n) (h : Sites P Q R f J s M)
    (hz : z ∈ s) : Bound (inward 1 2) (center z Z) (-14) := by
  have t := h.tie hz
  have hp : (border (center z P)).coeff 14 ≠ 0 := by
    rw [border_coeff]
    change entry (center z P) 0 (7*2) ≠ 0
    rw [h.initial hz h.first]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (nodes_simple hz)) (h.unit _ hz))
  have hq : Bound (inward 1 2) (center z (den s*Q)) (-28) := by
    rw [map_mul]
    exact ((den_weight hz).mul t.second).mono (by decide)
  exact Moment.bound (N := 8) t.first hq (by rw [wt_inward,idx_left,idx_right]; decide)
    hp (Eightfold.center_bound c.box.left z) (c.shift z)

theorem Clearing.site (c : Clearing P Q Z s n) (h : Sites P Q R f J s M)
    (hz : z ∈ s) (he : ε = (derivative (nodes s)).eval z) :
    Site (center z P) (center z Q) (MvPolynomial.C (ε^7)⁻¹*center z Z) (ε^7*M.eval z) J := by
  subst ε
  have t := h.tie hz
  have hn := pow_ne_zero 7 (nodes_simple hz)
  refine ⟨mul_ne_zero hn (h.unit _ hz),h.jn,t.first,t.second,
    (c.low h hz).C_mul _,h.initial hz h.first,h.initial hz h.second,h.centered z,?_⟩
  intro i j hi he
  obtain ⟨L,hL,hl⟩ := Cleared.shift hz
  have hr := x_dvd_entry (c.shift z) hi j
  rw [entry_sub,sub_eq_zero,map_mul,den,center_vertical,pow_comp,hL,mul_pow,← coeffX_coeff,
    coeffX_vertical_mul] at hr
  obtain ⟨F,hF⟩ := weight_dvd (k := 21) t.second (i := i) (l := j-7) (by omega)
  have hh : X^7*L^7*(X^(j-7)*F) = X^j*(L^7*F) := by
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by omega : 7 ≤ j)]
  rw [hF,hh,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_pow,hl] at hr
  rw [mul_left_comm,entry_scale,← hr,← mul_assoc,inv_mul_cancel₀ hn,one_mul,← coeffX_coeff,hF,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]

theorem Clearing.dvd (c : Clearing P Q Z s n) (h : Sites P Q R f J s M)
    (hk : 2*i+k ≤ 14) : nodes s^k ∣ coeffX Z i := by
  by_cases he : coeffX Z i = 0
  · rw [he]; exact dvd_zero _
  apply GD.dvd_of_orders ((nodes_monic s).pow k).ne_zero
  intro z
  rw [order_pow (nodes_monic s).ne_zero,nodes_order]
  split
  · rename_i hz
    rw [mul_one,le_rootMultiplicity_iff he]
    have hd := weight_dvd (k := 14) (c.low h hz) hk
    rw [coeffX_center] at hd
    obtain ⟨F,hF⟩ := hd
    have hh := congrArg (fun g : K[X] => g.comp (X-C z)) hF
    simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at hh
    exact ⟨_,hh⟩
  simp

end J2.Seven348.Cleared
