module

public import J2.ThreeEightyFour.TriadRows

/-! # Reverse slices and the canonical translation through order two -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

def mirror (G : K[X]) (L : ℤ) (P : Plane K) :=
  subst (x K) (moveY G) (reindex (dir 1 (-2)) L 1 P)

def rho (b : K) := (1:K[X])-C b*X

def correction (b : K) (f : K[X]) :=
  -(1+2*C b*X+3*(C b*X)^2)*reflect 2 f

omit [CharZero K] [IsAlgClosed K] in
theorem clear_error (b : K) (f : K[X]) :
    X^3 ∣ rho b^2 * correction b f + reflect 2 f := by
  refine ⟨(4*C b^3-3*C b^4*X)*reflect 2 f,?_⟩
  unfold rho correction
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem rev_base (b : K) (n : ℕ) : reflect (2*n) (base b^n) = rho b^n := by
  have hb : reflect 2 (base b) = rho b := by
    rw [base,show 2 = 1+1 by rfl,reflect_mul _ _ (natDegree_X.le) (natDegree_X_sub_C b).le,
      reflect_one_X,one_mul,sub_eq_add_neg,reflect_add,reflect_neg,reflect_C,reflect_one_X,pow_one]
    rfl
  induction n with
  | zero => rw [pow_zero,pow_zero,reflect_one,mul_zero,pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,reflect_mul _ _ _ (base_degree b).le,ih,hb,pow_succ]
    rw [natDegree_pow,base_degree,Nat.mul_comm]

omit [CharZero K] [IsAlgClosed K] in
theorem rev_slice {L : ℤ} (h : Bound (dir 1 (-2)) P L) (he : (n:ℤ)-2*j = L) :
    slice (reindex (dir 1 (-2)) L 1 P) j = reflect n (slice P j) := by
  ext i
  rw [coeff_reflect]
  rcases le_or_gt i n with h'|h'
  · rw [revAt_le h',slice_coeff,slice_coeff]
    apply h.reindex_entry; omega
  rw [revAt_eq_self_of_lt h',coeff_eq_zero_of_natDegree_lt
      ((h.invert_level.slice_degree (j := j) (n := n) (by omega)).trans_lt h'),
    coeff_eq_zero_of_natDegree_lt ((h.slice_degree (j := j) (n := n) (by omega)).trans_lt h')]

omit [CharZero K] [IsAlgClosed K] in
theorem move_next (hp : Bound (axis 1) P (↑(m+1 : ℕ))) (G : K[X]) :
    slice (subst (x K) (moveY G) P) m = slice P m-slice P (m+1)*(m+1:K[X])*G := by
  have hu : Bound (axis 1) (along (slice P (m+1))*y K^(m+1)) (↑(m+1:ℕ)) := by
    simpa using (along_bound (slice P (m+1))).mul (bound_y_pow K (m+1))
  have ht := (hp.sub hu).drop_slice (by rw [slice_sub,slice_along_mul,slice_y_pow]; simp)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ht
  have he := ht.slice_moveY G
  have hal (f : K[X]) : subst (x K) (moveY G) (along f) = along f := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial i z => simp [← C_mul_X_pow_eq_monomial]
  rw [map_sub,map_mul,hal,map_pow,subst_y,slice_sub,slice_sub,slice_along_mul,
    slice_along_mul,slice_moveY_next,slice_y_pow,ite_eq_right (by omega)] at he
  linear_combination he

omit [CharZero K] [IsAlgClosed K] in
theorem mirror_top {L : ℤ} (h : Bound (dir 1 (-2)) P L)
    (hy : Bound (axis 1) P (↑j)) (he : (n:ℤ)-2*j = L) (G : K[X]) :
    slice (mirror G L P) j = reflect n (slice P j) := by
  rw [mirror,(reindex_y _ hy).slice_moveY,rev_slice h he]

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.error (h : Rows P b c f) (hr : Bound (dir 1 (-2)) P 144)
    (hy : Bound (axis 1) P 48) :
    X^3 ∣ slice (mirror (correction b f) 144 P) 47 := by
  have hl : (-(48:K[X])*f).natDegree ≤ 2 := by
    rw [show -(48:K[X]) = C (-48:K) by rw [map_neg,map_ofNat]]
    exact (natDegree_C_mul_le _ _).trans h.low
  have hh : (base b^118).natDegree ≤ 2*118 := by rw [natDegree_pow,base_degree]
  rw [mirror,move_next (m := 47) (reindex_y _ hy),
    rev_slice hr (n := 238) (by decide),rev_slice hr (n := 240) (by decide),
    h.top,h.next,reflect_C_mul,reflect_C_mul,
    show (238:ℕ) = 2*118+2 by decide,reflect_mul _ _ hh hl,rev_base,
    show (240:ℕ) = 2*120 by decide,rev_base,
    show -(48:K[X]) = C (-48:K) by rw [map_neg,map_ofNat],reflect_C_mul,map_neg,map_ofNat]
  have he := dvd_mul_of_dvd_right (clear_error b f) (-(48:K[X])*C c*rho b^118)
  convert he using 1
  push_cast
  rw [show (120:ℕ) = 118+2 by decide,pow_add]
  ring

end J2.ThreeEightyFour.Triad
