module

public import J2.GD.Positive.Theta

/-! # Low degree of a variation of a (9,12) terminal pair -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {z a J v : K} {i n : ℕ}

variable {A B R S T : K[X]}

def flow (A B R S : K[X]) := 9*A*S-12*B*R

structure Variation (n : ℕ) (J : K) (A B R S : K[X]) : Prop where
  pos : 0 < n
  bound : n ≤ 4
  nz : J ≠ 0
  left : A.natDegree = 9
  right : B.natDegree = 12
  change : R.natDegree ≤ 9
  first : (B^3-A^4).natDegree ≤ 29
  next : (3*B^2*S-4*A^3*R).natDegree ≤ 29
  jac : 9*A*derivative B-12*derivative A*B = C J
  linear : 9*A*derivative S+(9-n:K[X])*R*derivative B-
    (derivative A*((12-n:K[X])*S)+derivative R*(12*B)) = 0

namespace Variation

omit [CharZero K] [IsAlgClosed K] in
theorem small (h : Variation n J A B R S) : (flow A B R S).natDegree ≤ 14 := by
  by_cases hu : flow A B R S = 0
  · simp [hu]
  have he : B^2*flow A B R S = 3*A*(3*B^2*S-4*A^3*R)-12*R*(B^3-A^4) := by
    unfold flow;ring
  have hb : B ≠ 0 := fun e => by have := h.right; simp [e] at this
  have hm : ∀ (t : K[X]) (u : ℕ), t.natDegree ≤ 9 → ∀ g : K[X], g.natDegree ≤ 29 →
      (u*t*g).natDegree ≤ 38 := by
    intro t u ht g hg
    have hv := natDegree_mul_le (p := (u:K[X])) (q := t)
    rw [natDegree_natCast] at hv
    exact natDegree_mul_le.trans (by omega)
  have hk : (B^2*flow A B R S).natDegree ≤ 38 := by
    rw [he]
    exact natDegree_sub_le_of_le (hm A 3 h.left.le _ h.next) (hm R 12 h.change _ h.first)
  rw [natDegree_mul (pow_ne_zero _ hb) hu,natDegree_pow,h.right] at hk
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem solve (h : Variation n J A B R S) :
    let U := flow A B R S
    (↑(21-n:ℕ):K[X])*C J*R = ↑(21-n:ℕ)*U*derivative A-9*A*derivative U ∧
    (↑(21-n:ℕ):K[X])*C J*S = ↑(21-n:ℕ)*U*derivative B-12*B*derivative U := by
  let U := flow A B R S
  have he : derivative U + (↑(21-n:ℕ):K[X])*(R*derivative B-derivative A*S) = 0 := by
    rw [Nat.cast_sub (h.bound.trans (by decide))]
    simp only [U,flow,map_sub,derivative_mul]
    norm_num
    linear_combination h.linear
  constructor
  · unfold U flow at *
    linear_combination 9*A*he - (↑(21-n:ℕ):K[X])*R*h.jac
  · unfold U flow at *
    linear_combination 12*B*he - (↑(21-n:ℕ):K[X])*S*h.jac

omit [IsAlgClosed K] in
theorem degree (h : Variation n J A B R S) : (flow A B R S).natDegree ≤ 1 := by
  by_cases hu : flow A B R S = 0
  · simp [hu]
  have ha : A ≠ 0 := fun e => by have := h.left; simp [e] at this
  have hx := h.bound
  have hd := h.small
  have he : (21-n)*A.natDegree ≠ 9*(flow A B R S).natDegree := by rw [h.left];omega
  obtain ⟨_,ht⟩ := GD.theta_degree ha hu he
  rw [GD.theta_eq,Nat.cast_ofNat,← h.solve.1,h.left] at ht
  have hl : (X*((↑(21-n:ℕ):K[X])*C J*R)).natDegree ≤ 10 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have hk := natDegree_mul_le (p := (↑(21-n:ℕ):K[X])*C J) (q := R)
    have hm := natDegree_mul_le (p := (↑(21-n:ℕ):K[X])) (q := C J)
    rw [natDegree_natCast,natDegree_C] at hm
    have := h.change
    omega
  omega


omit [CharZero K] [IsAlgClosed K] in
theorem read (h : Variation n J A B R S) (i : ℕ)
    (he : flow A B R S = C v*X+C a) :
    (↑(21-n:ℕ):K)*J*R.coeff i =
      (↑(21-n:ℕ)*i-9)*v*A.coeff i+↑(21-n:ℕ)*a*((i+1:ℕ):K)*A.coeff (i+1) := by
  let d := (↑(21-n:ℕ):K)
  have ht : C (d*J)*R = C (d*v)*(X*derivative A) - C (9*v)*A+C (d*a)*derivative A := by
    have hh := h.solve.1
    rw [he,map_add,derivative_mul,derivative_C,derivative_C,derivative_X] at hh
    simp only [map_mul,map_ofNat,d,map_natCast]
    linear_combination hh
  have hz := congrArg (fun T : K[X] => T.coeff i) ht
  change (C _ * _).coeff _ = (_ : K[X]).coeff _ at hz
  rw [coeff_C_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_derivative] at hz
  have hi : (X*derivative A).coeff i = i*A.coeff i := GD.radial_coeff A i
  rw [hi] at hz
  unfold d at hz
  push_cast
  linear_combination hz

omit [IsAlgClosed K] in
theorem line (h : Variation n J A B R S)
    (ha : A.coeff 8 = 0) (hr : R.coeff 8 = 0) :
    ∃ v : K, flow A B R S = C v*X ∧
      (↑(21-n:ℕ):K)*J*R.coeff 9 = (↑(21-n:ℕ)*9-9)*v*A.coeff 9 := by
  let U := flow A B R S
  have hh := eq_X_add_C_of_natDegree_le_one h.degree
  have hv := h.read 8 hh
  rw [ha,hr] at hv
  have hu : A.coeff 9 ≠ 0 := by
    rw [← h.left,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun e => by have := h.left;simp [e] at this
  have hd : (↑(21-n:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.bound;omega)
  have hz : U.coeff 0 = 0 := by
    norm_num [hd,hu] at hv
    exact hv
  have ht := h.read 9 hh
  change U.coeff 0 = 0 at hz
  refine ⟨U.coeff 1,?_,?_⟩
  · exact hh.trans (by rw [show (flow A B R S).coeff 0 = 0 from hz,map_zero,add_zero])
  simpa only [show (flow A B R S).coeff 0 = 0 from hz,Nat.cast_ofNat,mul_zero,zero_mul,add_zero]
    using ht

omit [IsAlgClosed K] in
theorem vanish (h : Variation n J A B R S)
    (ha : A.coeff 8 = 0) (hr : R.coeff 8 = 0) (hs : R.coeff 9 = 0) : R = 0 ∧ S = 0 := by
  obtain ⟨v,hv,hh⟩ := h.line ha hr
  have hu : A.coeff 9 ≠ 0 := by
    rw [← h.left,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun e => by have := h.left;simp [e] at this
  have hd : (↑(21-n:ℕ):K)*9-9 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show (21-n)*9 ≠ 9 by have := h.bound;omega)
  rw [hs,mul_zero,eq_comm] at hh
  have he : v = 0 := by simpa [hu,hd] using hh
  have ht := h.solve
  have hc : (↑(21-n:ℕ):K[X]) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.bound;omega)
  simp only [hv,he,map_zero,zero_mul,mul_zero,sub_zero] at ht
  simpa [hc,h.nz] using ht


omit [IsAlgClosed K] in
theorem fourth (h : Variation 4 J A B R S)
    (ha : A.coeff 8 = 0) (hr : R.coeff 8 = 0)
    (hs : z*R.coeff 9 = 12*a*A.coeff 9) :
    12*C z*R = C a*(17*X*derivative A-9*A) ∧
    12*C z*S = C a*(17*X*derivative B-12*B) := by
  obtain ⟨v,hv,hh⟩ := h.line ha hr
  have hu : A.coeff 9 ≠ 0 := by
    rw [← h.left,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun e => by have := h.left;simp [e] at this
  have he : 12*C z*C v = 17*C J*C a := by
    have hx : 12*z*v = 17*J*a := by
      apply mul_right_cancel₀ hu
      norm_num at hh
      linear_combination (17*J*hs-z*hh)/12
    simpa [map_ofNat] using congrArg (C : K →+* K[X]) hx
  have ht := h.solve
  simp only [hv,derivative_mul,derivative_C,derivative_X] at ht
  norm_num at ht
  have hc : 17*C J ≠ 0 := mul_ne_zero (by norm_num) (C_ne_zero.mpr h.nz)
  constructor
  · apply mul_left_cancel₀ hc
    linear_combination 12*C z*ht.1 + (17*X*derivative A-9*A)*he
  · apply mul_left_cancel₀ hc
    linear_combination 12*C z*ht.2 + (17*X*derivative B-12*B)*he

end Variation

end J2.ThreeEightyFour.Wheel
