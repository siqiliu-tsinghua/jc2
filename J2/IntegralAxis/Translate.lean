module

public import J2.IntegralAxis.Layout

/-! # Translation to a zero penultimate coefficient -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

theorem shift_derivative (r : K) (A : Polynomial K) :
    taylorAlgHom r (derivative A) = derivative (taylorAlgHom r A) := by
  change taylor r (derivative A) = derivative (taylor r A)
  simp [taylor_apply,derivative_comp]

theorem shift_flow (r s u : K) (k i : ℕ) (A : Polynomial K) :
    taylorAlgHom r (flow k i s u A) = flow k i s (u+r*s) (taylorAlgHom r A) := by
  have hx : taylorAlgHom r X = X+C r := taylor_X r
  have hc (x : K) : taylorAlgHom r (C x) = C x := taylor_C r x
  simp only [flow,map_sub,map_add,map_mul,hx,hc,shift_derivative]
  ring

theorem Layout.shift (h : Layout k s u j v w a b c d A B H M) (r : K) :
    Layout k s (u+r*s) j v (w+r*v) a (b+2*r*a) (c+r*b+r^2*a) d
      (taylor r A) (taylor r B) (taylor r H) (taylor r M) := by
  have hx : taylorAlgHom r X = X+C r := taylor_X r
  have hc (x : K) : taylorAlgHom r (C x) = C x := taylor_C r x
  have hd (A : Polynomial K) : (taylorAlgHom r A).natDegree = A.natDegree := natDegree_taylor A r
  refine ⟨h.hk,by rw [natDegree_taylor,h.degA],by rw [natDegree_taylor,h.degB],
    by rw [natDegree_taylor]; exact h.degH,by rw [natDegree_taylor]; exact h.degM,?_,h.jn,?_,?_,?_,?_⟩
  · have e := congrArg (taylorAlgHom r) h.angle
    simp only [br,map_sub,map_mul,map_natCast,hc,shift_derivative] at e
    exact e
  · by_contra! he
    exact h.nonzero.elim (· he.1) (fun hn => hn.elim (· he.2.1) (· (by simpa [he.2.1] using he.2.2)))
  · have e := h.second
    rw [← hd] at e
    simp only [map_sub,map_mul,map_ofNat,map_pow,shift_flow] at e
    exact e
  · have e := h.third
    rw [← hd] at e
    simp only [map_sub,map_add,map_mul,map_ofNat,map_pow,shift_flow] at e
    exact e
  have he : taylorAlgHom r (squareTerm a b c) =
      squareTerm a (b+2*r*a) (c+r*b+r^2*a) := by
    simp only [squareTerm,map_add,map_mul,map_pow,hx,hc,map_ofNat]; ring
  have hl : taylorAlgHom r (linearTerm v w) = linearTerm v (w+r*v) := by
    simp only [linearTerm,map_add,map_mul,hx,hc]; ring
  have e := congrArg (taylorAlgHom r) h.response
  simp only [br,triple,map_sub,map_add,map_mul,map_ofNat,map_natCast,shift_flow,
    shift_derivative,he,hl,hc] at e
  exact e

theorem kill_next [CharZero K] (ha : A.natDegree = n+1) :
    ∃ r : K, (taylor r A).coeff n = 0 := by
  let f := hasseDeriv n A
  have hd : f.natDegree ≤ 1 := (natDegree_hasseDeriv_le ..).trans (by omega)
  have hn : f.coeff 1 ≠ 0 := by
    unfold f
    rw [hasseDeriv_coeff,add_comm 1,Nat.choose_succ_self_right]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
    rw [← ha,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  refine ⟨-(f.coeff 0)/f.coeff 1,?_⟩
  rw [taylor_coeff]
  change eval _ f = 0
  conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hd]
  rw [eval_add,eval_mul,eval_C,eval_C,eval_X,mul_div_cancel₀ _ hn,neg_add_cancel]

theorem scale_flow (r s u : K) (k i : ℕ) (A : Polynomial K) :
    flow k i s u (C r*A) = C r*flow k i s u A := by
  rw [flow,flow,derivative_C_mul]; ring

theorem Layout.scale (h : Layout k s u j v w a b c d A B H M) (hr : r ≠ 0) (ht : t ≠ 0) :
    Layout k s u (r*t*j) v w a b c (r*d) (C r*A) (C t*B) (C r*H) (C r*M) := by
  refine ⟨h.hk,by rw [natDegree_C_mul hr,h.degA],by rw [natDegree_C_mul ht,h.degB],
    (natDegree_C_mul_le ..).trans_lt h.degH,(natDegree_C_mul_le ..).trans_lt h.degM,?_,
    mul_ne_zero (mul_ne_zero hr ht) h.jn,h.nonzero,?_,?_,?_⟩
  · rw [map_mul,map_mul,← h.angle]
    simp only [br,derivative_C_mul]
    ring
  · rw [scale_flow,show 3*(C r*A)*(C r*H)-(C r*flow k 3 s u A)^2 =
        C (r^2)*(3*A*H-flow k 3 s u A^2) by rw [map_pow]; ring]
    exact (natDegree_C_mul_le ..).trans h.second
  · rw [scale_flow,show 27*(C r*A)^2*(C r*M)-9*(C r*A)*(C r*flow k 3 s u A)*(C r*H)+
        2*(C r*flow k 3 s u A)^3 =
        C (r^3)*(27*A^2*M-9*A*flow k 3 s u A*H+2*flow k 3 s u A^3) by rw [map_pow]; ring]
    exact (natDegree_C_mul_le ..).trans h.third
  have e := h.response
  simp only [triple,scale_flow,br,derivative_C_mul,map_mul] at e ⊢
  linear_combination C r*e

theorem HasLayout.normalize [CharZero K] (h : HasLayout K k) :
    ∃ (s u j v w a b c d : K) (A B H M : Polynomial K), Layout k s u j v w a b c d A B H M ∧
    A.Monic ∧ B.Monic ∧ A.coeff (3*k-1) = 0 := by
  obtain ⟨s,u,j,v,w,a,b,c,d,A,B,H,M,hh⟩ := h
  have hk := hh.hk
  obtain ⟨r,hr⟩ := kill_next (n := 3*k-1) (A := A) (by rw [hh.degA]; omega)
  have ha : taylor r A ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor r A).natDegree by rw [natDegree_taylor,hh.degA]; omega)
  have hb : taylor r B ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor r B).natDegree by rw [natDegree_taylor,hh.degB]; omega)
  have hl := (hh.shift r).scale (inv_ne_zero (leadingCoeff_ne_zero.mpr ha))
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hb))
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl,?_,?_,?_⟩
  · rw [mul_comm]; exact GD.unit_monic ha
  · rw [mul_comm]; exact GD.unit_monic hb
  rw [coeff_C_mul,hr,mul_zero]

end J2.IntegralAxis
