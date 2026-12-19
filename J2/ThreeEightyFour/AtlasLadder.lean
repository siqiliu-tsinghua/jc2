module

public import J2.ThreeEightyFour.AtlasPivot

/-! # Second division and two constant remainders -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ}

/-- A second division and two scalar remainders. -/
structure Ladder (q : ℕ) (U V H e Z w c g R : K[X]) (d t : K) : Prop
    extends Pivot q U V H e Z w c where
  dw : w.natDegree = q-5
  dc : c.natDegree = q-6
  dg : g.natDegree = 1
  dr : R.natDegree ≤ q-6
  divide : Z = g*w+R
  uu : U = 8*g^2*w+16*g*R+C d
  hh : H = C d*w-8*R^2
  ww : w = g*c+C t

theorem folded (h : Pivot q U V H e Z w c)
    (hz : Z = g*w+R) (hu : U = 8*g^2*w+16*g*R+D) :
    8*e^2*H+e*(-8*g*w*(w-g*c)+8*R*w-16*R*(w-g*c)+c*D)-w*(w-g*c)+c*R-27*U = 0 := by
  linear_combination h.third - c*h.first - (c-8*w*e)*hz - c*e*hu

variable [CharP K p]

theorem Pivot.degrees (h : Pivot q U V H e Z w c) (hp : 40 < p) :
    Z.natDegree = q-4 ∧ w.natDegree = q-5 ∧ c.natDegree = q-6 ∧ c ≠ 0 := by
  have hq := h.range
  have du := h.du
  have dv := h.dv
  have dh := h.dh
  have de := h.de
  have n8 : (8:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Blocks.scalar (K := K) (n := 8) (by decide) (by omega : 8 < p))
  have dz := le_antisymm h.dz (le_of_not_gt (h.short hp))
  have nz := ne_zero_of_natDegree_gt (show 0 < Z.natDegree by omega)
  have ne := ne_zero_of_natDegree_gt (show 0 < e.natDegree by omega)
  have h₁ : (8*Z^2).natDegree = 2*Z.natDegree := by
    rw [natDegree_mul n8 (pow_ne_zero 2 nz),natDegree_ofNat,natDegree_pow];omega
  have h₂ : (w*U).natDegree = 2*Z.natDegree := by
    rw [h.second,natDegree_add_eq_left_of_natDegree_lt (by omega),h₁]
  have nw' := ne_zero_of_natDegree_gt (show 0 < (w*U).natDegree by omega)
  have nw := left_ne_zero_of_mul nw'
  rw [natDegree_mul nw (right_ne_zero_of_mul nw')] at h₂
  have hd : (8*w*e*Z).natDegree = w.natDegree+1+Z.natDegree := by
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero n8 nw) ne) nz,
      natDegree_mul (mul_ne_zero n8 nw) ne,natDegree_mul n8 nw,natDegree_ofNat,de,zero_add]
  have hr : (w^2-8*e^2*H+27*U).natDegree ≤ q-3 := by compute_degree; omega
  have ht : (c*V).natDegree = w.natDegree+1+Z.natDegree := by
    rw [h.third,show w^2+8*w*e*Z-8*e^2*H+27*U =
      8*w*e*Z+(w^2-8*e^2*H+27*U) by ring,natDegree_add_eq_left_of_natDegree_lt
      (by omega),hd]
  have nc := ne_zero_of_natDegree_gt (show 0 < (c*V).natDegree by omega)
  rw [natDegree_mul (left_ne_zero_of_mul nc) (right_ne_zero_of_mul nc)] at ht
  exact ⟨dz,by omega,by omega,left_ne_zero_of_mul nc⟩

theorem Pivot.ladder (h : Pivot q U V H e Z w c) (hp : 40 < p) :
    ∃ g R d t, Ladder q U V H e Z w c g R d t := by
  obtain ⟨dz,dw,dc,_⟩ := h.degrees hp
  have hq := h.range
  have du := h.du
  have dh := h.dh
  have de := h.de
  have n8 : (8:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (Blocks.scalar (K := K) (n := 8) (by decide) (by omega : 8 < p))
  have nw := ne_zero_of_natDegree_gt (show 0 < w.natDegree by omega)
  obtain ⟨g,R,dg,dr,hz⟩ := step_division dw (V := Z) (by omega) (by omega)
  let D := U-8*g^2*w-16*g*R
  have hu : U = 8*g^2*w+16*g*R+D := by dsimp only [D]; ring
  have hh : D*w = 8*R^2+H := by
    linear_combination h.second - w*hu + 8*(Z+g*w+R)*hz
  have dd : D.natDegree = 0 := by
    by_cases nd : D = 0
    · simp [nd]
    have ht : (D*w).natDegree ≤ q-5 := by rw [hh]; compute_degree; omega
    rw [natDegree_mul nd nw] at ht
    omega
  let T := w-g*c
  have ht : T.natDegree ≤ q-5 := by unfold T; compute_degree; omega
  have he : 8*e*g*w*T = 8*e^2*H+e*(8*R*w-16*R*T+c*D)-w*T+c*R-27*U := by
    dsimp only [T]
    linear_combination -folded h hz hu
  have dt : T.natDegree = 0 := by
    by_cases nt : T = 0
    · simp [nt]
    have hl : (8*e*g*w*T).natDegree ≤ q-3 := by rw [he];compute_degree; omega
    have ng := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
    have ne := ne_zero_of_natDegree_gt (show 0 < e.natDegree by omega)
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero n8 ne) ng) nw) nt,
      natDegree_mul (mul_ne_zero (mul_ne_zero n8 ne) ng) nw,
      natDegree_mul (mul_ne_zero n8 ne) ng,natDegree_mul n8 ne,natDegree_ofNat] at hl
    omega
  refine ⟨g,R,D.coeff 0,T.coeff 0,h,dw,dc,dg,by omega,hz,?_,?_,?_⟩
  · rw [← eq_C_of_natDegree_eq_zero dd]
    exact hu
  · rw [← eq_C_of_natDegree_eq_zero dd,hh,add_sub_cancel_left]
  rw [← eq_C_of_natDegree_eq_zero dt]
  unfold T
  ring

end J2.ThreeEightyFour.Atlas
