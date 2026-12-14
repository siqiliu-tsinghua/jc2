module

public import J2.TwoTwentyEight.Cleared
public import J2.GD.QuadraticVariation

/-! # The two first radial rows of a terminal sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q Z : Plane K} {J m u v w c : K}
    {d i j k : ℕ} {A B a b H F G : Polynomial K}

abbrev expandAt (d : ℕ) (P : Plane K) := reindex (inward 1 2) (-(d:ℤ)) 1 P
abbrev line (d i : ℕ) (P : Plane K) := coeffX (expandAt d P) i

theorem line_coeff (hp : Bound (inward 1 2) P (-(d:ℤ))) (i j : ℕ) :
    (line d i P).coeff j = entry (zoom 1 2 P) (i+d) j := by
  rw [coeffX_coeff,zoom_eq hp,entry_pad]
  rfl

theorem line_entry (hp : Bound (inward 1 2) P (-(d:ℤ))) (he : i+d = 2*k+j) :
    (line d i P).coeff j = entry P k j := by
  rw [line_coeff hp,he,← entry_zoom 1 (by decide : 0 < 2) P]
  simp only [one_mul]

theorem line_le (hp : Bound (inward 1 2) P (-(d:ℤ))) (i : ℕ) :
    (line d i P).natDegree ≤ i+d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [line_coeff hp,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem Site.degree (h : Site P Q Z m J) : (line 14 0 P).natDegree = 14 := by
  refine le_antisymm (line_le h.p _) (le_natDegree_of_ne_zero ?_)
  rw [line_entry h.p (k := 0) rfl,h.left]
  exact pow_ne_zero _ h.mn

theorem Site.equations (h : Site P Q Z m J) :
    let A := line 14 0 P
    let B := line 21 0 Q
    let a := line 14 1 P
    let b := line 21 1 Q
    2*A*derivative B-3*derivative A*B = C (2*J) ∧
    a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0 := by
  have he : localJac 2 3 (expandAt 14 P) (expandAt 21 Q) = x K^0*vertical (C (2*J)) := by
    have ht := inward_source h.p h.q h.source
    norm_num at ht ⊢
    exact ht
  constructor
  · have hx := congrArg border he
    rw [border_localJac,pow_zero,one_mul,border_vertical] at hx
    norm_num [line] at hx ⊢
    linear_combination hx
  have hx := congrArg (fun U => coeffX U 1) he
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [line] at hx ⊢
  linear_combination hx

theorem variation_coeff
    (h : 2*a = 2*(C u+C v*X+C w*X^2)*derivative A-
      derivative (C u+C v*X+C w*X^2)*A) (j : ℕ) :
    2*a.coeff (j+1) = 2*u*(j+2)*A.coeff (j+2) +
      v*(2*j+1)*A.coeff (j+1) + 2*w*(j-1)*A.coeff j := by
  have he := congrArg (fun p : Polynomial K => p.coeff (j+1)) h
  simp only [derivative_add,derivative_mul,derivative_C,derivative_pow,derivative_X] at he
  norm_num [map_ofNat] at he
  simp only [add_mul,mul_assoc,coeff_add,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_mul,coeff_X_pow_mul',coeff_derivative] at he
  cases j with
  | zero => norm_num at he ⊢; linear_combination he
  | succ j =>
    simp at he
    push_cast at he ⊢
    linear_combination he

variable [CharZero K]

structure Move (A B a b : Polynomial K) (u w c : K) : Prop where
  first : a = (C u+C w*X^2)*derivative A-C w*X*A
  second : 2*b = 2*(C u+C w*X^2)*derivative B-3*C w*X*B-C c*A

theorem Move.read (h : Move A B a b u w c) (j : ℕ) :
    a.coeff (j+1) = u*(j+2)*A.coeff (j+2)+w*(j-1)*A.coeff j := by
  have ht := variation_coeff (u := u) (v := 0) (w := w) (a := a) (A := A) (by
    rw [h.first,map_zero,zero_mul,add_zero,derivative_add,derivative_mul,derivative_C,
      derivative_C,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    ring) j
  linear_combination ht/2

theorem Site.moves (h : Site P Q Z m J) :
    ∃ u w c, Move (line 14 0 P) (line 21 0 Q) (line 14 1 P) (line 21 1 Q) u w c := by
  obtain ⟨hL,hh⟩ := h.equations
  obtain ⟨H,c,hH,ha,hb⟩ := GD.consecutive_variation (m := 2) (L := 2*J)
    (B := line 21 0 Q) (a := line 14 1 P) (b := line 21 1 Q)
    (by rw [h.degree]; decide) (by norm_num only; exact hL) (mul_ne_zero (by norm_num) h.jn)
    (by norm_num only [one_mul]; exact hh) (by rw [h.degree]; exact line_le h.p 1)
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, H = C u+C v*X+C w*X^2 := by
    refine ⟨H.coeff 0,H.coeff 1,H.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hz := variation_coeff ha 13
  have h₁ : (line 14 1 P).coeff 14 = 0 := by
    rw [line_coeff h.p]
    exact entry_zoom_zero _ (by decide : 0 < 2) (by decide)
  have h₂ : (line 14 0 P).coeff 13 = 0 := by
    rw [line_coeff h.p]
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

end J2.TwoTwentyEight
