module

public import J2.Integral364.Cubic

/-! # The first three equations determine the quadratic correction -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

omit [CharZero K] in
def cube (a b c : K) : K[X] := X^3+C a*X^2+C b*X+C c
def quad (m n r : K) : K[X] := C m*X^2+C n*X+C r
def tail (a b c k l m n r : K) := (C k*X+C l)*cube a b c+quad m n r
def small (k l m : K) := quad (2*k^2) (4*k*l) (2*l^2+4*k*m)

omit [CharZero K] in
theorem expand_cube (ht : T.Monic) (hd : T.natDegree = 3) :
    T = cube (T.coeff 2) (T.coeff 1) (T.coeff 0) := by
  have ha : T.coeff 3 = 1 := by rw [← hd,coeff_natDegree,ht.leadingCoeff]
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow,hd]
  norm_num [Finset.sum_range_succ,cube,ha]
  ring

omit [CharZero K] in
theorem expand_small (hd : M.natDegree ≤ 2) :
    M = quad (M.coeff 2) (M.coeff 1) (M.coeff 0) := by
  conv_lhs => rw [M.as_sum_range_C_mul_X_pow' (by omega : M.natDegree < 3)]
  norm_num [Finset.sum_range_succ,quad]
  ring

omit [CharZero K] in
theorem expand_tail (hd : L.natDegree ≤ 4) (a b c : K) :
    ∃ k l m n r, L = tail a b c k l m n r := by
  let k := L.coeff 4
  let l := L.coeff 3-k*a
  refine ⟨k,l,L.coeff 2-l*a-k*b,L.coeff 1-l*b-k*c,L.coeff 0-l*c,?_⟩
  conv_lhs => rw [L.as_sum_range_C_mul_X_pow' (by omega : L.natDegree < 5)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,tail,cube,quad,k,l,map_sub,map_mul]
  ring

def line7 (a _b _c k l m n _r : K) :=
  -156*(a*k*m-k*n-l*m)

def line6 (a b _c k l m n r : K) :=
  84*(-3*a^2*k*m+3*a*k*n+3*a*l*m-2*b*k*m+2*k*r+2*l*n+m^2)

def line5 (a b c k l m n r : K) :=
  4*(-24*a^3*k*m+24*a^2*k*n+24*a^2*l*m-117*a*b*k*m+69*a*k*r+69*a*l*n+12*a*m^2+48*b*k*n+
    48*b*l*m-45*c*k*m-5*k^3+45*l*r+45*m*n)

def line4 (a b c k l m n r : K) :=
  4*(-60*a^2*b*k*m+27*a^2*k*r+27*a^2*l*n+33*a*b*k*n+33*a*b*l*m-108*a*c*k*m-3*a*k^3+
    75*a*l*r+27*a*m*n-54*b^2*k*m+54*b*k*r+54*b*l*n+3*b*m^2+33*c*k*n+33*c*l*m-16*k^2*l+48*m*r+
    24*n^2)

def line3 (a b c k l m n r : K) :=
  4*(-48*a^2*c*k*m+30*a^2*l*r-48*a*b^2*k*m+39*a*b*k*r+39*a*b*l*n+18*a*c*k*n+18*a*c*l*m-
    10*a*k^2*l+30*a*m*r+15*a*n^2+9*b^2*k*n+9*b^2*l*m-99*b*c*k*m-b*k^3+60*b*l*r+9*b*m*n+
    39*c*k*r+39*c*l*n-6*c*m^2-17*k^2*m-17*k*l^2+51*n*r)

def line2 (a b c k l m n r : K) :=
  4*(-72*a*b*c*k*m+45*a*b*l*r+24*a*c*k*r+24*a*c*l*n-12*a*k^2*m-11*a*k*l^2+33*a*n*r-
    12*b^3*k*m+12*b^2*k*r+12*b^2*l*n+3*b*c*k*n+3*b*c*l*m-4*b*k^2*l+12*b*m*r+6*b*n^2-
    45*c^2*k*m+c*k^3+45*c*l*r-9*c*m*n+k^2*n-17*k*l*m-6*l^3+27*r^2)

def line1 (a b c k l m n r : K) :=
  4*(-24*a*c^2*k*m+30*a*c*l*r-8*a*k*l*m-4*a*l^3+18*a*r^2-24*b^2*c*k*m+15*b^2*l*r+9*b*c*k*r+
    9*b*c*l*n-8*b*k^2*m-5*b*k*l^2+15*b*n*r-6*c^2*k*n-6*c^2*l*m+2*c*k^2*l-6*c*m*r-3*c*n^2+
    3*k^2*r-k*l*n-8*k*m^2-4*l^2*m)

def line0 (_a b c k l m n r : K) :=
  4*(-12*b*c^2*k*m+15*b*c*l*r-4*b*k*l*m-2*b*l^3+9*b*r^2-3*c^2*k*r-3*c^2*l*n-4*c*k^2*m+
    c*k*l^2-3*c*n*r+3*k*l*r-4*k*m*n-2*l^2*n)

omit [CharZero K] in
set_option maxHeartbeats 1800000 in
theorem expand_eqn (a b c k l m n r : K) :
    eqn (cube a b c) (tail a b c k l m n r) (small k l m) =
      C (line7 a b c k l m n r)*X^7+
      C (line6 a b c k l m n r)*X^6+
      C (line5 a b c k l m n r)*X^5+
      C (line4 a b c k l m n r)*X^4+
      C (line3 a b c k l m n r)*X^3+
      C (line2 a b c k l m n r)*X^2+
      C (line1 a b c k l m n r)*X^1+
      C (line0 a b c k l m n r)*X^0 := by
  unfold eqn tail cube small quad line0 line1 line2 line3 line4 line5 line6 line7
  simp only [derivative_mul,derivative_X,derivative_C,derivative_pow,
    map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat]
  norm_num [map_ofNat]
  ring

theorem small_shape (h : eqn (cube a b c) (tail a b c k l m n r) M = C J)
    (ha : (cube a b c^3+tail a b c k l m n r).natDegree = 9)
    (hm : M.natDegree ≤ 2) : M = small k l m := by
  let T := cube a b c
  let L := tail a b c k l m n r
  let H := small k l m
  have hl : (eqn T L H).natDegree ≤ 7 := by
    rw [expand_eqn]
    compute_degree
  have hh : H.natDegree ≤ 2 := by unfold H small quad; compute_degree
  have he : theta 4 3 (T^3+L) (M-H) = X*(eqn T L H-C J) := by
    rw [← h]
    change theta 4 3 (T^3+L) (M-H) = X*(eqn T L H-eqn T L M)
    norm_num [theta_eq,derivative_add,derivative_sub,derivative_pow,map_ofNat,eqn]
    ring
  by_contra hn
  have hv : (theta 4 3 (T^3+L) (M-H)).natDegree ≤ 8 := by
    rw [he]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add natDegree_X.le
      ((natDegree_sub_le ..).trans (max_le hl (by simp))))
  change (T^3+L).natDegree = 9 at ha
  have ht := (natDegree_sub_le M H).trans (max_le hm hh)
  rw [(theta_degree (m := 4) (n := 3) (f := T^3+L) (g := M-H)
    (ne_zero_of_natDegree_gt (n := 0) (by omega)) (sub_ne_zero.mpr hn) (by omega)).2] at hv
  omega

end J2.Integral364
