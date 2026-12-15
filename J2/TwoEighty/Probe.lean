module

public import J2.TwoEighty.PairZoom

/-! # Matching the quadratic coefficients on both triple branches -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open MvPolynomial Cover Residue

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}
def left (a v j : K) := -2*a^2*(v+j)

def right (a t b v j : K) := 4*a^2*(b*v+t*j)

def corrected (a t u v b w j : K) := probe a t u b w (left a v j) (right a t b v j)

theorem swap (a t u v b w j : K) : corrected a t u v b w j = corrected a b w j t u v := by
  unfold corrected
  rw [show left a v j = left a j v by unfold left; ring,
    show right a t b v j = right a b t j v by unfold right; ring]
  unfold probe
  rw [mul_comm (line a t u)]

set_option maxHeartbeats 700000 in
theorem probe_test (a t u v b w j : K) (T : Plane K) :
    ∃ W, test 13 5 t u (zoom 13 5 (C v+x K*T)) (corrected a t u v b w j) = x K^13*W ∧
      border W = Polynomial.C (4*a^3*(t-b))*Polynomial.X := by
  let X := x K
  let S := zoom 13 5 T
  let A := C u+X^5*(C v+X^3*y K+X^5*S)
  let Z := C t+X^5*A
  let L := 2*C a*(C v+X^3*y K)
  let D := 2*C a*S+A^2
  let R : Plane K := 2*C a*(C t-C b)
  let E := 2*C a*(A-C w)+(Z-C b)^2
  let B := test 13 5 t u (zoom 13 5 (C v+x K*T))
  have hx : B (x K) = X^5 := by simp [B,test,X]
  have hz : B (y K) = Z := by
    simp only [B,test,Z,X,A,S,zoom,map_add,map_mul,subst_y,subst_x,subst_C]
    ring
  have hC (r : K) : B (C r) = C r := by simp [B,test]
  have hL : B (line a t u) = X^10*(L+X^5*D) := by
    simp only [line,map_add,map_mul,map_pow,map_sub,map_ofNat,hz,hx,hC]
    unfold Z D L A
    ring
  have hR : B (line a b w) = R+X^5*E := by
    simp only [line,map_add,map_mul,map_pow,map_sub,map_ofNat,hz,hx,hC]
    unfold R E Z
    ring
  let p := left a v j
  let q := right a t b v j
  let M := (C a+X^5*Z)*(L+X^5*D)
  let N := Z*(L+X^5*D)+C a*D
  let F := M*E+N*R+C p*(2*C a*A+Z^2)+C q*Z
  have hm : C a*L*R+C p*(2*C a*C t)+C q*C a = X^3*(C (4*a^3*(t-b))*y K) := by
    simp only [L,R,p,q,left,right,map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  refine ⟨C (4*a^3*(t-b))*y K+X^2*F,?_,by simp [X]⟩
  change B (probe a t u b w p q) = X^13*_
  simp only [probe,map_add,map_mul,map_pow,map_ofNat,hz,hx,hC,hL,hR]
  unfold F M N Z
  simp only [map_mul,map_pow,map_ofNat,map_sub] at hm ⊢
  linear_combination X^10*hm

end J2.TwoEighty
