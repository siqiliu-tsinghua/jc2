module

public import J2.ThreeEightyFour.AtlasFourStage
import J2.Residue.ReadZoom
import J2.Residue.Shifts
import J2.Residue.LevelZero
import J2.Residue.ScaleZero
import J2.Sixfold.Shift

/-! # A single degree-five test with contact of order four on the original axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

section Weight
open MvPolynomial
omit [CharZero K] [IsAlgClosed K]

/-- At the large root the leading term is a fourth power.  At the small
root the extra summands cancel the terms of orders two and three. -/
def fifth (a b c : K) : Plane K :=
  let F := y K - C a - C c*x K
  F^2*(y K*F^2-C (a*b)*x K^2*F+C (a*b*c)*x K^3)

theorem fifth_level (a b c : K) : Level (dir 1 1) (fifth a b c) 5 := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x K _
  have hy : Bound (dir 1 1) (y K) 1 := bound_y K _
  have hf := (hy.sub ((bound_C _ a).mono (by decide))).sub (hx.C_mul c)
  exact (hf.pow 2).mul (((hy.mul (hf.pow 2)).sub (((hx.pow 2).C_mul _).mul hf)).add
    ((hx.pow 3).C_mul _))

set_option maxHeartbeats 500000 in
theorem fifth_low (a b c : K) :
    x K^4 ∣ zoom 4 1 (subst (x K) (shiftY 2 (-b)) (fifth a b c)) := by
  simp only [fifth,zoom,shiftY,map_mul,map_add,map_sub,map_pow,
    subst_x,subst_y,subst_C,pow_one,map_neg]
  apply dvd_mul_of_dvd_right
  refine ⟨y K*(C a+C c*x K)^2+(x K^2*y K-C b)^2*
    (x K^4*y K-C b*x K^2-2*(C a+C c*x K))-C a*C b*(x K^2*y K-C b)-C b*C c^2,?_⟩
  ring

theorem fifth_high (a b c : K) :
    ∃ G : Plane K, border G = Polynomial.C a*Polynomial.X^4 ∧
      zoom 5 4 (subst (x K) (shiftY 1 c) (center a (fifth a b c))) = x K^20*G := by
  refine ⟨(x K^5*y K+C c*x K^4+C a)*y K^4-
    C a*C b*x K^3*y K^3+C a*C b*C c*x K^2*y K^2,by simp,?_⟩
  simp only [fifth,zoom,center,shiftY,map_mul,map_add,map_sub,map_pow,
    subst_x,subst_y,subst_C,pow_one,add_sub_cancel_right]
  ring

end Weight

omit [CharZero K] in
theorem Remaining.fifth_response (h : Remaining P Q f a b J) (c : K) :
    Value (center a P) (center a (fifth a b c*Q)) 48 2048 39 0 := by
  apply h.response (n := 100) _ _ (by decide) (by decide)
  · exact above_level (n := 101) h.left.top ((fifth_level a b c).mul h.right.top)
      (by rw [h.face.first]; exact pow_ne_zero _ h.face.monic.ne_zero)
      (by rw [h.face.first,Polynomial.natDegree_pow,h.face.degree]) (by decide) (by decide) (by decide)
  rw [map_mul,map_mul,zoom_eq (m := 96) h.right.low,show 100 = 4+96 by decide,pow_add]
  exact mul_dvd_mul (fifth_low a b c) (dvd_mul_right _ _)

variable {l : List ℕ}

omit [CharZero K] in
theorem fifth_site (h : Remaining P Q f a b J)
    (d : FourFork (center a P) (center a Q) U V H L l) :
    ∃ G : Plane K, border G = Polynomial.C a*Polynomial.X^4 ∧
      AtIndex (focus 5 4 48 U) (G*focus 5 4 72 V) 48 2048 11 0 := by
  obtain ⟨c,hp,hq⟩ := Sixfold.linear d.path d.tie (by decide : 5 ≤ 2*4)
  obtain ⟨T,ht,hT⟩ := fifth_high a b c
  have hv := (h.fifth_response c).shift (by decide) (by decide : 0 < 1) c
  rw [map_mul,map_mul,← hp,← hq] at hv
  refine ⟨T,ht,hv.zoom_to (n := 380) (by decide) (by decide) (by decide) d.tie.first
    ?_ rfl (by decide)⟩
  rw [map_mul,hT,zoom_eq (m := 360) d.tie.second]
  change _ * (x K^360*focus 5 4 72 V) = _
  ring

theorem fifth_stage (h : Remaining P Q f a b J)
    (d : FourFork (center a P) (center a Q) U V H L l) :
    ∃ (A B G : Plane K) (D : K), Stage A B (GD.unitLeading (col H)) L D l ∧
      border G = Polynomial.C a*Polynomial.X^4 ∧ AtIndex A (G*B) 48 2048 11 0 := by
  obtain ⟨α,β,J',hα,_,hs⟩ := stage h d
  obtain ⟨T,ht,hT⟩ := fifth_site h d
  exact ⟨_,_,T,_,hs,ht,by rw [mul_left_comm]; exact hT.scale_zero hα β⟩

end J2.ThreeEightyFour.Atlas
