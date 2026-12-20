module

public import J2.ThreeNinetyOne.Eleven.Site

/-! # First variation at the ramified point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Poles TwoTwentyEight
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J β u v w c : K} {H A B a b f g s : K[X]} {i j k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Site.degree (h : Site P Q f g s β J) : (line 44 0 P).natDegree = 44 := by
  rw [line,coeffX_zero]
  exact h.term.da

omit [CharZero K] [IsAlgClosed K] in
theorem Site.equations (h : Site P Q f g s β J) :
    let A := line 44 0 P
    let B := line 55 0 Q
    let a := line 44 1 P
    let b := line 55 1 Q
    4*A*derivative B-5*derivative A*B = C (2*J) ∧
    3*a*derivative B-5*derivative a*B+4*A*derivative b-4*derivative A*b = 0 := by
  have he : localJac 4 5 (expandAt 44 P) (expandAt 55 Q) = x K^0*vertical (C (2*J)) := by
    have ht := inward_source h.p h.q h.equation
    norm_num at ht ⊢
    exact ht
  constructor
  · have hx := congrArg border he
    rw [border_localJac,pow_zero,one_mul,border_vertical] at hx
    norm_num [line] at hx ⊢
    linear_combination hx
  · have hx := congrArg (fun U => coeffX U 1) he
    rw [coeffX_x_vertical] at hx
    simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      coeffX_dy,coeffX_radial] at hx
    norm_num [line] at hx ⊢
    linear_combination hx

structure Drift (A B a b : K[X]) (u w c : K) : Prop where
  p : a = (C u+C w*X^2)*derivative A-C w*X*A
  q : 4*b = 4*(C u+C w*X^2)*derivative B-5*C w*X*B-C c*A

omit [IsAlgClosed K] in
theorem Site.moves (h : Site P Q f g s β J) :
    ∃ u w c, Drift (line 44 0 P) (line 55 0 Q) (line 44 1 P) (line 55 1 Q) u w c := by
  obtain ⟨hL,hh⟩ := h.equations
  obtain ⟨H,c,hH,ha,hb⟩ := GD.consecutive_variation (m := 4) (L := 2*J)
    (B := line 55 0 Q) (a := line 44 1 P) (b := line 55 1 Q)
    (by rw [h.degree]; decide) (by norm_num only; exact hL) (mul_ne_zero (by norm_num) h.jn)
    (by norm_num only [one_mul]; exact hh) (by rw [h.degree]; exact line_le h.p 1)
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, H = C u+C v*X+C w*X^2 := by
    refine ⟨H.coeff 0,H.coeff 1,H.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hz := variation_coeff ha 43
  have h₁ : (line 44 1 P).coeff 44 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have h₂ : (line 44 0 P).coeff 43 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have htop : entry P 0 44 = β^4 := by
    rw [← line_entry (d := 44) (i := 0) h.p rfl,line,coeffX_zero]
    exact h.term.leadA
  norm_num only [h₁,h₂,coeff_eq_zero_of_natDegree_lt
    (show (line 44 0 P).natDegree < 45 by rw [h.degree]; decide),
    line_entry (d := 44) (i := 0) h.p (k := 0) (j := 44) rfl,htop] at hz
  have hv : v = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (87:K) ≠ 0) (pow_ne_zero 4 h.term.unit))
    linear_combination -hz
  subst v
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨u,w,c,?_,?_⟩ <;> apply mul_left_cancel₀ (show (2:Polynomial K) ≠ 0 by norm_num)
  all_goals simp only [line,coeffX_zero]
  · linear_combination ha
  · linear_combination hb

omit [CharZero K] [IsAlgClosed K] in
theorem Input.first_coeff (h : Input P Q R β J) : entry P 0 45 = 4*β^3 := by
  rw [entry,← border_coeff,h.data.first,mul_pow,← pow_mul,show 45 = 1+11*4 by rfl,coeff_X_pow_mul]
  have hd := congrArg (fun A : K[X] => A.coeff 0) (derivative_pow (X+C β) 4)
  simp only [coeff_derivative] at hd
  norm_num [coeff_zero_eq_eval_zero] at hd
  exact hd

omit [IsAlgClosed K] in
theorem Input.quadratic (h : Input P Q R β J) (t : Site P Q f g s β J)
    (m : Drift (line 44 0 P) (line 55 0 Q) (line 44 1 P) (line 55 1 Q) u w c) :
    43*β*w = 4 := by
  have hd : 2*line 44 1 P = 2*(C u+C (0:K)*X+C w*X^2)*derivative (line 44 0 P)-
      derivative (C u+C (0:K)*X+C w*X^2)*line 44 0 P := by
    rw [m.p]
    norm_num [derivative_mul,derivative_pow,map_ofNat]
    ring
  have hz := variation_coeff hd 44
  have hl : (line 44 0 P).coeff 44 = β^4 := by
    rw [line,coeffX_zero]
    exact t.term.leadA
  norm_num only [line_entry (d := 44) (i := 1) t.p (k := 0) (j := 45) rfl,h.first_coeff,
    coeff_eq_zero_of_natDegree_lt (show (line 44 0 P).natDegree < 46 by rw [t.degree]; decide),
    hl] at hz
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) (pow_ne_zero 3 h.nz))
  linear_combination -hz

end J2.ThreeNinetyOne.Eleven
