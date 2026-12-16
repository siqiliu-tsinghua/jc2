module

public import J2.TwinQuint.Input

/-! # Translation of the quadratic coordinate and removal of the square term -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

omit [CharZero K] in
theorem remove_square (hr : System A B F (G+C a*A^2) H I N j h U V) :
    System A B F G H (I-2*C a*A*F) (N-C a*(F^2+2*A*H)) j h U V := by
  obtain ⟨h₁,h₂⟩ := hr.subtract_square
  refine ⟨hr.angle,h₁,h₂,?_⟩
  have h₃ := hr.third
  simp only [br,map_add,map_sub,derivative_mul,derivative_pow,derivative_C,
    derivative_ofNat] at h₃ ⊢
  norm_num [map_ofNat] at h₃ ⊢
  linear_combination h₃

omit [CharZero K] in
set_option maxHeartbeats 550000 in
theorem translate (hr : raw A B F G H I N j c L) (d : K) :
    raw A B (F+2*C d*A) (G+5*C d*B) (H+C d*F+C d^2*A)
      (I+4*C d*G+10*C d^2*B) (N+3*C d*I+6*C d^2*G+10*C d^3*B)
      j (c+2*d) (L+C (d*c+d^2)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hr
  refine ⟨h₀,?_,?_,?_⟩
  all_goals
    simp only [vari,br,second,third,map_add,map_mul,map_pow,derivative_mul,derivative_C,
      derivative_ofNat,derivative_pow] at h₀ h₁ h₂ h₃ ⊢
    norm_num [map_ofNat] at h₀ h₁ h₂ h₃ ⊢
  · linear_combination h₁+6*C d*h₀
  · linear_combination h₂+5*C d*h₁+15*C d^2*h₀
  · linear_combination h₃+4*C d*h₂+10*C d^2*h₁+20*C d^3*h₀

def affine (s u : K) := C s*X+C u

structure Moved (A B H I N : K[X]) (j s u w d : K) : Prop where
  degA : A.natDegree = 10
  degB : B.natDegree = 25
  jn : j ≠ 0
  wn : w ≠ 0
  width : (4*A*H-(affine s u*derivative A)^2).natDegree ≤ 10
  equations : raw A B (affine s u*derivative A) (affine s u*derivative B) H I N j
    (s/3) (affine w d)

theorem move (hm : QuadraticPair 2 5 P Q R J) :
    ∃ A B H I N : K[X], ∃ j s u w d : K, Moved A B H I N j s u w d := by
  obtain ⟨j,c,w,d,hj,hw,he⟩ := extract hm
  have ha := hm.first.degree
  have hb := hm.second.degree
  have hf := hm.first.low 1 (by decide)
  unfold raw at he
  obtain ⟨s,u,b,hs,hF,hG⟩ := he.flow_first hj ha hf
  rw [hG] at he
  have ht := translate (remove_square he) (5*s)
  have hs' : c+2*(5*s) = s/3 := by
    have h := mul_left_cancel₀ hj hs
    norm_num at h
    linear_combination h/3
  have hF' : coeffX P 1+2*C (5*s)*coeffX P 2 = affine s u*derivative (coeffX P 2) := by
    rw [hF,flow,affine]
    norm_num [map_ofNat]; ring
  have hG' : flow 5 5 s u (coeffX Q 5)+5*C (5*s)*coeffX Q 5 =
      affine s u*derivative (coeffX Q 5) := by
    rw [flow,affine]
    norm_num [map_ofNat]; ring
  rw [hF',hG',hs',add_assoc (C w*X),← map_add] at ht
  refine ⟨_,_,_,_,_,_,_,_,_,_,ha,hb,hj,hw,?_,ht⟩
  rw [← hF',show 4*coeffX P 2*(coeffX P 0+C (5*s)*coeffX P 1+C (5*s)^2*coeffX P 2)-
    (coeffX P 1+2*C (5*s)*coeffX P 2)^2 = 4*coeffX P 2*coeffX P 0-coeffX P 1^2 by ring]
  exact hm.width

end J2.TwinQuint
