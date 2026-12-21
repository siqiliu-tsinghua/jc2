module

public import J2.TwentyFour396.Source

/-! # Dilation at the sevenfold orbit and the two Euler operators -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {k h D : K}

abbrev heavy := dir (-3) (-1)

def scaled (r : ℕ) (P : Plane K) := reindex heavy (-(7*(r:ℤ))) 0 P

def side (m : ℤ) (P : Plane K) := (m:Plane K)*P - y K*pderiv 1 P

def bracket (P Q : Plane K) :=
  side 9 P * radial 8 Q - radial 6 P * side 12 Q

theorem reindex_cross (w : Weight) (A : ℤ) (i j : ℕ) (c : K) :
    reindex w A 0 (C c*(x K^i*y K^j)) =
      C c*(x K^(A-(i*w 0+j*w 1)).toNat*y K^i) := by
  have he := monomial_pair (idx i j) c
  rw [idx_left,idx_right] at he
  rw [← he,reindex_term,wt_pair,idx_left,idx_right]

theorem side_eq {w : Weight} {A : ℤ} (hp : Bound w P A) (m : ℤ) :
    side m (reindex w A 0 P) = reindex w A 0 (radial m P) := by
  have hx : reindex w (w 0) 0 (x K) = y K := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_idx]
  have he := (bound_x K w).reindex_mul (hp.partial 0) 0
  rw [show w 0 + (A-w 0) = A by omega,hx] at he
  rw [side,radial,map_sub,reindex_int_mul,he,reindex_partial]

theorem scale_eq (hp : Bound heavy P (-21)) (hq : Bound heavy Q (-28)) :
    bracket (scaled 3 P) (scaled 4 Q) =
      reindex heavy (-49) 0 (-(y K)*localJac 9 12 P Q) := by
  change side 9 (reindex heavy (-21) 0 P)*radial (36+ -28) (reindex heavy (-28) 0 Q) -
    radial (27+ -21) (reindex heavy (-21) 0 P)*side 12 (reindex heavy (-28) 0 Q) = _
  rw [side_eq hp,side_eq hq,hp.reindex_external,hq.reindex_external,
    ← (hp.radial 9).reindex_mul (hq.external 36),← (hp.external 27).reindex_mul (hq.radial 12),
    ← map_sub]
  congr 1
  norm_num [localJac,radial,weightedEuler,heavy]
  ring

def loadTerm (k h D : K) : Plane K :=
  C (2*k)*y K^16*(1+x K-C h*x K^3*y K-C D*x K^6*y K^2)

theorem scaled_source (hp : Bound heavy P (-21)) (hq : Bound heavy Q (-28))
    (he : localJac 9 12 P Q = C (-(2*k))*x K^16*(y K+1-C h*x K-C D*x K^2)) :
    bracket (scaled 3 P) (scaled 4 Q) = loadTerm k h D := by
  have hh : -(y K)*localJac 9 12 P Q =
      C (2*k)*(x K^16*y K^1)+C (2*k)*(x K^16*y K^2)-
        C (2*k*h)*(x K^17*y K^1)-C (2*k*D)*(x K^18*y K^1) := by
    rw [he,map_neg,map_mul (C : K →+* Plane K) (2*k) h,map_mul (C : K →+* Plane K) (2*k) D]
    ring
  rw [scale_eq hp hq,hh,map_sub,map_sub,map_add,reindex_cross,reindex_cross,
    reindex_cross,reindex_cross]
  norm_num [heavy,loadTerm]
  ring

end J2.TwentyFour396
