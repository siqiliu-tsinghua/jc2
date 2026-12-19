module

public import J2.ThreeEightyFour.HalfSite
public import J2.DoubleSeven.Variation

/-! # The first two variations along the half step -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Poles TwoTwentyEight
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z u v : K} {H A B f g s : K[X]} {i j k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem Site.degree (h : Site P Q f g s u J) : (line 46 0 P).natDegree = 46 := by
  rw [line,coeffX_zero]
  exact h.term.da

omit [CharZero K] [IsAlgClosed K] in
theorem Site.equations (h : Site P Q f g s u J) :
    let A := line 46 0 P
    let B := line 69 0 Q
    let a := line 46 1 P
    let b := line 69 1 Q
    let D := line 46 2 P
    let E := line 69 2 Q
    2*A*derivative B-3*derivative A*B = C (2*J) ∧
    a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0 ∧
    -3*derivative D*B+2*A*derivative E-derivative A*E+
      a*derivative b-2*derivative a*b = 0 := by
  have he : localJac 2 3 (expandAt 46 P) (expandAt 69 Q) = x K^0*vertical (C (2*J)) := by
    have ht := inward_source h.p h.q h.equation
    norm_num at ht ⊢
    exact ht
  constructor
  · have hx := congrArg border he
    rw [border_localJac,pow_zero,one_mul,border_vertical] at hx
    norm_num [line] at hx ⊢
    linear_combination hx
  constructor
  · have hx := congrArg (fun U => coeffX U 1) he
    rw [coeffX_x_vertical] at hx
    simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      coeffX_dy,coeffX_radial] at hx
    norm_num [line] at hx ⊢
    linear_combination hx
  have hx := congrArg (fun U => coeffX U 2) he
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [line] at hx ⊢
  linear_combination hx

omit [IsAlgClosed K] in
theorem Site.moves {m : K} (h : Site P Q f g s m J) :
    ∃ u w c, Move (line 46 0 P) (line 69 0 Q) (line 46 1 P) (line 69 1 Q) u w c := by
  obtain ⟨hL,hh,_⟩ := h.equations
  obtain ⟨H,c,hH,ha,hb⟩ := GD.consecutive_variation (m := 2) (L := 2*J)
    (B := line 69 0 Q) (a := line 46 1 P) (b := line 69 1 Q)
    (by rw [h.degree]; decide) (by norm_num only; exact hL) (mul_ne_zero (by norm_num) h.jn)
    (by norm_num only [one_mul]; exact hh) (by rw [h.degree]; exact line_le h.p 1)
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, H = C u+C v*X+C w*X^2 := by
    refine ⟨H.coeff 0,H.coeff 1,H.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hz := variation_coeff ha 45
  have h₁ : (line 46 1 P).coeff 46 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have h₂ : (line 46 0 P).coeff 45 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have htop : entry P 0 46 = m^2 := by
    rw [← line_entry (d := 46) (i := 0) h.p rfl,line,coeffX_zero]
    exact h.term.leadA
  norm_num only [h₁,h₂,coeff_eq_zero_of_natDegree_lt
    (show (line 46 0 P).natDegree < 47 by rw [h.degree]; decide),
    line_entry (d := 46) (i := 0) h.p (k := 0) (j := 46) rfl,htop] at hz
  have hv : v = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (91:K) ≠ 0) (pow_ne_zero 2 h.term.unit))
    linear_combination -hz
  subst v
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨u,w,c,?_,?_⟩ <;> apply mul_left_cancel₀ (show (2:Polynomial K) ≠ 0 by norm_num)
  · simp only [line,coeffX_zero]
    linear_combination ha
  simp only [line,coeffX_zero]
  linear_combination hb

/-- The multiple of the small row in the large row is recorded separately.
It does not affect the residues of the quotient. -/
structure Rows (A B a b D E V : K[X]) (r w c d : K) : Prop where
  degree : V.natDegree ≤ 3
  first : a = (C r+C w*X^2)*derivative A-C w*X*A
  other : 2*(b+C c*A) = 2*(C r+C w*X^2)*derivative B-3*C w*X*B
  small : 6*D = 3*(C r+C w*X^2)*derivative a-C (3*w/2)*X*a+
    3*V*derivative A-2*derivative V*A+C d
  large : 2*(E+C c*a) = (C r+C w*X^2)*derivative (b+C c*A)-C w*X*(b+C c*A)+
    V*derivative B-derivative V*B

set_option maxHeartbeats 720000 in
omit [IsAlgClosed K] in
theorem Site.rows (t : Site P Q f g s u J) :
    ∃ V r w c d, Rows (border (expandAt 46 P)) (border (expandAt 69 Q))
      (line 46 1 P) (line 69 1 Q) (line 46 2 P) (line 69 2 Q) V r w c d := by
  obtain ⟨r,w,c,m⟩ := t.moves
  let A := line 46 0 P
  let B := line 69 0 Q
  let a := line 46 1 P
  let b := line 69 1 Q
  let D := line 46 2 P
  let E := line 69 2 Q
  obtain ⟨h₀,h₁,h₂⟩ := t.equations
  have half (y : K) : C y = 2*C (y/2) := by
    rw [← map_ofNat (C : K →+* K[X]) 2,← map_mul]; congr 1; ring
  have h₃ : 2*(b+C (c/2)*A) = 2*(C r+C w*X^2)*derivative B-3*C w*X*B := by
    have hc := m.second
    rw [half c] at hc
    unfold A B b
    linear_combination hc
  have ht := DoubleSeven.homogeneous_of_rows (u := r/2) (w := w/2)
    (A := A) (B := B) (a := a) (b := b+C (c/2)*A) (D := D) (E := E+C (c/2)*a)
    (by have h := m.first; rw [half r,half w] at h; unfold a A; linear_combination h)
    (by rw [half r,half w] at h₃; apply mul_left_cancel₀ (by norm_num : (2 : K[X]) ≠ 0); linear_combination h₃)
    (by
      simp only [derivative_add,derivative_mul,derivative_C,zero_mul,zero_add]
      unfold A B a b
      linear_combination h₁)
    (by
      simp only [derivative_add,derivative_mul,derivative_C,zero_mul,zero_add]
      unfold A B a b D E
      linear_combination h₂)
  have ha : A.natDegree = 46 := t.degree
  have hb : B.natDegree = 69 := by
    rw [show B = _ from coeffX_zero (expandAt 69 Q)]
    exact t.term.db
  obtain ⟨V,d,hd,hp,hq⟩ := GD.cubic_variation (by rw [ha]; decide)
    (by rw [ha,hb]) h₀ (mul_ne_zero (by norm_num) t.jn) ht (by
      have hd : D.natDegree ≤ 48 := line_le t.p 2
      have hx : a.natDegree ≤ 47 := line_le t.p 1
      have hy := natDegree_derivative_le a
      rw [ha,DoubleSeven.correction]
      compute_degree; omega)
  rw [← coeffX_zero,← coeffX_zero (expandAt 69 Q)]
  refine ⟨V,r,w,c/2,d,hd,m.first,h₃,?_,?_⟩
  · have hw : C (3*w/2) = 3*C (w/2) := by
      rw [mul_div_assoc,map_mul,map_ofNat]
    rw [DoubleSeven.correction,Nat.cast_one] at hp
    rw [half r,half w,hw]
    unfold a D at hp
    linear_combination hp
  rw [DoubleSeven.correction,Nat.cast_ofNat] at hq
  rw [half r,half w]
  unfold a b E at hq
  linear_combination hq

end J2.ThreeEightyFour.Half
