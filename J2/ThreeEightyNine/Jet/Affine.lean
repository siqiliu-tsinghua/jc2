module

public import J2.ThreeEightyNine.Jet.Packet

/-! # Affine changes of sites and homogeneous changes of weights -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}

def lin (r s : K) := C r*X+C s
def move (r s e : K) (L : K[X]) := C e * L.comp (lin r⁻¹ (-(r⁻¹*s)))

theorem lin_inv (hr : r ≠ 0) (s : K) :
    (lin r⁻¹ (-(r⁻¹*s))).comp (lin r s) = X := by
  simp only [lin,add_comp,mul_comp,C_comp,X_comp,neg_comp,map_neg,map_mul]
  have h := congrArg (C (R:=K)) (inv_mul_cancel₀ hr)
  rw [map_mul,map_one] at h
  linear_combination X*h

theorem move_comp (hr : r ≠ 0) (s e : K) (L : K[X]) :
    (move r s e L).comp (lin r s) = C e*L := by
  rw [move,mul_comp,C_comp,comp_assoc,lin_inv hr,comp_X]

theorem move_degree (r s e : K) (L : K[X]) : (move r s e L).natDegree ≤ L.natDegree := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  have h : (lin r⁻¹ (-(r⁻¹*s))).natDegree ≤ 1 := by
    unfold lin
    exact natDegree_add_le _ _ |>.trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; decide))
  exact (Nat.mul_le_mul_left _ h).trans (by simp)

theorem change_values {V : K[X]} (h : V.comp (lin r s) = C e*L) (a : K) :
    V.eval (r*a+s) = e*L.eval a ∧
    r*(derivative V).eval (r*a+s) = e*(derivative L).eval a := by
  constructor
  · have hv := congrArg (Polynomial.eval a) h
    rw [eval_comp] at hv
    simpa [lin] using hv
  have hv := congrArg (Polynomial.eval a) (congrArg derivative h)
  rw [derivative_comp,Polynomial.eval_mul] at hv
  rw [eval_comp] at hv
  simp only [lin,derivative_mul,derivative_C,map_add,derivative_X,mul_one,zero_mul,zero_add,
    add_zero,eval_C,Polynomial.eval_mul,Polynomial.eval_add,eval_X] at hv
  exact hv

theorem sqVal_aff (a b c x r s d : K) :
    sqVal (r*a+s) (r*b+s) (r*c+s) (d*x) = r^2*d^2*sqVal a b c x := by
  unfold sqVal; ring

theorem cubVal_aff {V : K[X]} (h : V.comp (lin r s) = C e*L) (a b c x d : K) :
    cubVal (r*a+s) (r*b+s) (r*c+s) (d*x) V = e*(r^2*d)^3*cubVal a b c x L := by
  unfold cubVal
  rw [(change_values h a).1]
  ring

theorem slope_aff {V : K[X]} (h : V.comp (lin r s) = C e*L) (a b c x y z u d : K) :
    eqSlope (r*a+s) (r*b+s) (r*c+s) (d*x) (d*y) (d*z) (r*d*u) V =
    r*d*e*eqSlope a b c x y z u L := by
  unfold eqSlope tang
  obtain ⟨hv,hw⟩ := change_values h a
  rw [hv]
  linear_combination 3*r*d*(a-b)*(a-c)*x*hw

theorem Packet.affine {V : K[X]} (g : Packet a b c x y z u v w L)
    (h : V.comp (lin r s) = C e*L) (d : K) :
    Packet (r*a+s) (r*b+s) (r*c+s) (d*x) (d*y) (d*z) (r*d*u) (r*d*v) (r*d*w) V := by
  constructor
  · rw [sqVal_aff,sqVal_aff,g.pair]
  · rw [sqVal_aff,sqVal_aff]
    have he (A B k : K) : alt (k*A) (k*B) = k^3*alt A B := by unfold alt; ring
    rw [he,g.choices,mul_zero]
  · rw [cubVal_aff h,cubVal_aff h,g.left]
  · rw [cubVal_aff h,cubVal_aff h,g.right]
  · rw [slope_aff h,g.atA,mul_zero]
  · rw [slope_aff h,g.atB,mul_zero]
  · rw [slope_aff h,g.atC,mul_zero]
  · linear_combination r^2*d^2*g.uv
  · linear_combination r^2*d^2*g.uw
  · linear_combination r^2*d^2*g.vw

theorem change_cubic (hr : r ≠ 0) (s a b c : K) :
    cubic (r*a+s) (r*b+s) (r*c+s) = move r s (r^3) (cubic a b c) := by
  let g := lin r⁻¹ (-(r⁻¹*s))
  have he (x : K) : X-C (r*x+s) = C r*(g-C x) := by
    have hj := congrArg (C (R:=K)) (mul_inv_cancel₀ hr)
    rw [map_mul,map_one] at hj
    simp only [g,lin,map_add,map_mul,map_neg]
    linear_combination (C s-X)*hj
  rw [cubic,he,he,he,move,cubic,mul_comp,mul_comp,map_pow]
  simp only [sub_comp,X_comp,C_comp,g]
  ring

theorem move_clock (hr : r ≠ 0) (s d e : K)
    (hc : clockOp (cubic a b c) L W = C q) :
    clockOp (cubic (r*a+s) (r*b+s) (r*c+s)) (move r s d L) (move r s e W) =
    C (r^2*d*e*q) := by
  have he := congrArg (fun P : K[X] => P.comp (lin r⁻¹ (-(r⁻¹*s)))) hc
  simp only [clockOp,sub_comp,mul_comp,C_comp,ofNat_comp] at he
  rw [change_cubic hr]
  have hj := congrArg (C (R:=K)) (mul_inv_cancel₀ hr)
  rw [map_mul,map_one] at hj
  let g := lin r⁻¹ (-(r⁻¹*s))
  have hg : derivative g = C r⁻¹ := by simp [g,lin,derivative_mul]
  have ho (M : K[X]) (j : K) : derivative (move r s j M) =
      C j*C r⁻¹*(derivative M).comp g := by
    rw [move,derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp]
    change C j*(derivative g*(derivative M).comp g) = _
    rw [hg,mul_assoc]
  rw [clockOp,ho,ho,ho]
  simp only [move,map_mul,map_pow]
  dsimp only [g]
  linear_combination C r^3*C r⁻¹*C d*C e*he + C r^2*C d*C e*C q*hj

end J2.ThreeEightyNine.Jet
