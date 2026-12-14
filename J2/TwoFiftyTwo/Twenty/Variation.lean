module

public import J2.TwoFiftyTwo.Twenty.Leading

/-! # Removing the linear Jacobian term before the radial variation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial
open Residue hiding line
open TwoTwentyEight (line expandAt line_entry line_le line_coeff line_difference line_monomial Move variation_coeff)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ} {M : Polynomial K} {m n u w c d : K}

theorem Point.degree (h : Point P Q Z B δ J m n) : (line 14 0 P).natDegree = 14 := by
  refine le_antisymm (line_le h.p _) (le_natDegree_of_ne_zero ?_)
  rw [line_entry h.p (k := 0) rfl,h.left]
  exact pow_ne_zero _ h.mn

theorem Point.equations (h : Point P Q Z B δ J m n) :
    let A := line 14 0 P
    let T := line 21 0 Q
    let a := line 14 1 P
    let t := line 21 1 Q
    2*A*derivative T-3*derivative A*T = C (2*J*B) ∧
    a*derivative T-3*derivative a*T+2*A*derivative t-2*derivative A*t = C (2*J)*X := by
  have he : localJac 2 3 (expandAt 14 P) (expandAt 21 Q) =
      x K^0*vertical (C (2*J*B)) + x K^1*vertical (C (2*J)*X) +
        x K^2*vertical (C (2*J*δ)) := by
    have ht := reindex_inward h.p h.q 8 12
    rw [h.source_terms,reindex_int_mul,map_add,map_add,reindex_term,reindex_term,reindex_term] at ht
    norm_num [wt_inward,expandAt] at ht ⊢
    rw [ht,map_ofNat]
    ring
  constructor
  · have hx := congrArg border he
    rw [border_localJac] at hx
    norm_num [TwoTwentyEight.line] at hx ⊢
    linear_combination hx
  have hx := congrArg (fun U => coeffX U 1) he
  rw [coeffX_add,coeffX_add,coeffX_x_vertical,coeffX_x_vertical,coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [TwoTwentyEight.line] at hx ⊢
  linear_combination hx

def adjust (r : K) (A a : Polynomial K) := a-C r*X*A

theorem corrected [CharZero K] {A T a t : Polynomial K} (hb : B ≠ 0)
    (hL : 2*A*derivative T-3*derivative A*T = C (2*J*B))
    (h : a*derivative T-3*derivative a*T+2*A*derivative t-2*derivative A*t = C (2*J)*X) :
    let a' := adjust (B⁻¹/2) A a
    let t' := adjust (3*B⁻¹/4) T t
    a'*derivative T-3*derivative a'*T+2*A*derivative t'-2*derivative A*t' = 0 := by
  have he : C B⁻¹*C (2*J*B) = C (2*J) := by
    rw [← map_mul,mul_left_comm,inv_mul_cancel₀ hb,mul_one]
  have h₂ : 2*C (B⁻¹/2) = C B⁻¹ := by rw [← map_ofNat C (n := 2),← map_mul]; field_simp
  have h₄ : 4*C (3*B⁻¹/4) = 3*C B⁻¹ := by
    rw [← map_ofNat C (n := 4),← map_ofNat C (n := 3),← map_mul,← map_mul]
    field_simp
  simp only [adjust,map_sub,derivative_mul,derivative_C,derivative_X,zero_mul,
    zero_add,mul_one]
  apply mul_left_cancel₀ (show (2:Polynomial K) ≠ 0 by norm_num)
  linear_combination 2*h - 2*C B⁻¹*X*hL - 2*X*he -
    (X*A*derivative T - 3*A*T - 3*X*derivative A*T)*h₂ -
    (A*T+X*A*derivative T-X*derivative A*T)*h₄

abbrev pchange (B : K) (P : Plane K) :=
  adjust (B⁻¹/2) (line 14 0 P) (line 14 1 P)
abbrev qchange (B : K) (Q : Plane K) :=
  adjust (3*B⁻¹/4) (line 21 0 Q) (line 21 1 Q)

theorem Point.moves [CharZero K] (h : Point P Q Z B δ J m n) :
    ∃ u w c, Move (line 14 0 P) (line 21 0 Q) (pchange B P) (qchange B Q) u w c := by
  obtain ⟨hL,hh⟩ := h.equations
  have hc := corrected h.bn hL hh
  have hd : (pchange B P).natDegree ≤ (line 14 0 P).natDegree+1 := by
    rw [h.degree]
    have h₁ := line_le (d := 14) h.p 1
    have h₂ := h.degree
    simp only [line,coeffX_zero] at h₂
    unfold pchange adjust
    compute_degree; omega
  obtain ⟨H,c,hH,ha,hb⟩ := GD.consecutive_variation (m := 2) (L := 2*J*B)
    (B := line 21 0 Q) (a := pchange B P) (b := qchange B Q)
    (by rw [h.degree]; decide) (by norm_num only; exact hL) (mul_ne_zero (mul_ne_zero (by norm_num) h.jn) h.bn)
    (by norm_num only [one_mul]; exact hc) hd
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, H = C u+C v*X+C w*X^2 := by
    refine ⟨H.coeff 0,H.coeff 1,H.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hz := variation_coeff ha 13
  have h₂ : (line 14 0 P).coeff 13 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have h₁ : (pchange B P).coeff 14 = 0 := by
    rw [pchange,adjust,coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul,h₂,mul_zero,sub_zero,
      line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  norm_num only [h₁,h₂,coeff_eq_zero_of_natDegree_lt
    (show (line 14 0 P).natDegree < 15 by rw [h.degree]; decide),
    line_entry (d := 14) (i := 0) h.p (k := 0) (j := 14) rfl,h.left] at hz
  have hv : v = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (27:K) ≠ 0) (pow_ne_zero 2 h.mn))
    linear_combination -hz
  subst v
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨u,w,c,?_,?_⟩ <;> apply mul_left_cancel₀ (show (2:Polynomial K) ≠ 0 by norm_num)
  · simp only [line,coeffX_zero]
    linear_combination ha
  simp only [line,coeffX_zero]
  linear_combination hb

abbrev Movement (P Q : Plane K) (B u w c : K) :=
  Move (line 14 0 P) (line 21 0 Q) (pchange B P) (qchange B Q) u w c

variable [CharZero K]

theorem Point.speed (h : Point P Q Z B δ J m n) (v : Movement P Q B u w c) :
    (26*(B*w)+1)*m = 4*B*n := by
  have ha := v.read 14
  rw [pchange,adjust,coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul,
    line_entry (d := 14) (i := 1) h.p (k := 0) (j := 15) rfl,
    line_entry (d := 14) (i := 0) h.p (k := 0) (j := 14) rfl,
    coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; decide),h.next,h.left] at ha
  apply mul_right_cancel₀ h.mn
  norm_num at ha
  linear_combination -2*B*ha - m^2*mul_inv_cancel₀ h.bn

theorem Point.adjusted (h : Point P Q Z B δ J m n) :
    let A := line 14 0 P
    let T := line 21 0 Q
    let F := line 14 0 Z
    let G := line 14 1 Z
    (A*G+pchange B P*F-(X^7*qchange B Q+7*C (9*B⁻¹/28)*X^8*T)).natDegree ≤ 13 := by
  obtain ⟨h₀,h₁⟩ := h.high
  have he : C (B⁻¹/2)+7*C (9*B⁻¹/28) = C (3*B⁻¹/4)+C (2*B⁻¹) := by
    rw [← map_ofNat C (n := 7),← map_mul,← map_add,← map_add]
    congr 1
    ring
  dsimp only [pchange,qchange,adjust]
  have hd := (natDegree_C_mul_le (B⁻¹/2) (X*(line 14 0 P*line 14 0 Z-X^7*line 21 0 Q))).trans
    (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq natDegree_X) h₀))
  refine Eq.trans_le (congrArg natDegree ?_) ((natDegree_sub_le ..).trans (max_le h₁ hd))
  linear_combination -X^8*line 21 0 Q*he

end J2.TwoFiftyTwo.Twenty
