module

public import J2.FoldPlane.Adjust

/-! # A representative with empty fourth, sixth and eighth diagonal entries -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {H : Polynomial K} {A B D E M N : Plane K}
variable {T Z : Plane K} {c t u v : K}
variable [CharZero K]

/-- The polynomial representative chosen to remove the fourth-order
    translation. We only use U up to order six and V up to order nine. -/
structure Shift (P Q W A M N U V E : Plane K) (z J : K) : Prop extends Ten U V E J where
  first_low : Agree 7 U (P+step z*(2*A))
  second_low : Agree 7 V (Q+step z*(3*A^2))
  companion : ∃ t, E = W+step z*(2*(A*M))+launch 6 t V
  fourth : tab U 4 4 = 0
  eighth : tab V 8 8 = 0
  sixth : tab E 6 6 = 0
  top : Bound (axis 0) U 6
  higher : ∃ u, 2*V = 2*(A+step z)^3+3*(A+step z)*(U-(A+step z)^2)+N+2*launch 8 u A

theorem Model.shift (g : Model P Q A D N) (h : Source P Q W J)
    (ha : (border A).eval 0 ≠ 0) (hw : Agree 3 W (A^2*M)) :
    ∃ U V E z, Shift P Q W A M N U V E z J := by
  have hn : border A ≠ 0 := fun e => ha (by rw [e,Polynomial.eval_zero])
  have h₀ : tab A 0 0 ≠ 0 := by
    rw [tab,entry,← border_coeff,Polynomial.coeff_zero_eq_eval_zero]
    exact ha
  obtain ⟨z,hz⟩ := resolve 4 P (Q := 2*A) (by
    rw [tab,show (2:Plane K) = C 2 by rw [map_ofNat],entry_scale]
    exact mul_ne_zero (by norm_num) h₀)
  let R := A+step z
  obtain ⟨U,Z,hu,ht⟩ := cut_x (R^2+D) 7
  let D' := U-R^2
  have hd : Agree 7 D' D := by
    refine ⟨-Z,?_⟩
    unfold D'
    linear_combination -hu
  have hd' : x K^3 ∣ D' := by
    exact (dvd_sub_left g.low).mp (hd.weaken (by decide))
  let V := C (2:K)⁻¹*(2*R^3+3*R*D'+N)
  have hv : Model U V R D' N := by
    refine ⟨by unfold D'; ring,?_,hd',g.high⟩
    unfold V
    rw [← mul_assoc,← map_ofNat (C : K →+* Plane K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),
      map_one,one_mul]
  have hv' : Model U V (A+C z*diag K 4) D' N := hv
  have hfg := g.change hv' hd
  rw [h.uv] at hfg
  obtain ⟨hl,hr⟩ := g.shifted hv hd
  let G := W+step z*(2*(A*M))
  obtain ⟨hl',hr'⟩ := h.move hn g.low_rows.1 g.low_rows.2 hw hl hr (Agree.refl G)
  have hh : Ten U V G J := ⟨hfg,hl',hr'⟩
  have hp : Agree 3 U (A^2) := by
    have he : Agree 3 (P+step z*(2*A)) P := by
      rw [Agree,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (step_dvd _)) _
    exact ((hl.weaken (by decide)).trans he).trans g.low_rows.1
  obtain ⟨u,he⟩ := resolve 8 V h₀
  let T := V+launch 8 u A
  have hT : Agree 7 T V := by
    unfold T
    rw [Agree,add_sub_cancel_left]
    exact (pow_dvd_pow _ (by decide : 7 ≤ 8)).trans (launch_dvd _ _ _)
  have hai : Agree 3 T (A^3) := by
    have hd : Agree 3 (Q+step z*(3*A^2)) Q := by
      rw [Agree,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (step_dvd _)) _
    exact (((hT.trans hr).weaken (by decide)).trans hd).trans g.low_rows.2
  have hx : tab T 0 0 ≠ 0 := by
    rw [tab,hai.entry_eq (by decide : 0 < 3),entry,← border_coeff,map_pow,
      Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow]
    exact pow_ne_zero _ ha
  obtain ⟨t,ht'⟩ := resolve 6 G hx
  refine ⟨U,T,_,z,(hh.shiftQ hp u).shiftW t,hl,hT.trans hr,⟨t,rfl⟩,?_,he,ht',ht,u,?_⟩
  · rw [tab,hl.entry_eq (by decide : 4 < 7)]
    exact hz
  unfold T
  rw [mul_add,hv.second]

end J2.FoldPlane
