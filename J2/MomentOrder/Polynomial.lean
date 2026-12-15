module

public import J2.MomentOrder.Finite
public import J2.Residue.Polynomial

/-! # Changing the centre of a polynomial moment after lower moments vanish -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q G R U V : Plane K} {W A : K[X]}
    {d i m E F c u : ℕ} {w : Weight}

theorem translated_fraction (h : Fraction P (y K^d*Q) m A R)
    (hz : Below P Q m d) (hm : 0 < m) (p : K[X]) :
    ∃ B S, B ≠ 0 ∧
      Fraction (subst (x K) (moveY p) P) (y K^d*subst (x K) (moveY p) Q) m (A*B) S ∧
      slice S (m-1) = B*slice R (m-1) := by
  have hg : Bound (axis 1) (moveY (-p)^d) d := by simpa using (bound_moveY (-p)).pow d
  obtain ⟨B,S,hB,g,hs⟩ := hz.replace h hg
  rw [slice_moveY_pow,one_mul] at hs
  have hu := g.move p
  rw [map_mul,map_pow,show subst (x K) (moveY p) (moveY (-p)) = y K by
    rw [moveY,moveY,map_sub,subst_y,subst_along,map_neg]; ring] at hu
  have hb : Bound (axis 1) S (↑(m-1:ℕ)) := g.low.mono (by omega)
  exact ⟨B,_,hB,hu,by rw [hb.slice_moveY,hs]⟩

theorem represent (h : Fraction P Q m A R) (ha : A ≠ 0)
    (hp : Bound (axis 1) P m) (ht : (slice P m).eval 0 = 1) (hm : 0 < m)
    (he : slice R (m-1) = A*slice P m*W) : Poly P Q m W := by
  obtain ⟨b,hq⟩ := bound_exists Q (axis 1)
  obtain ⟨n,S,g⟩ := fraction hp hm hq
  have hP : Top (axis 1) P m := by
    refine top_of_mem hp (m := idx 0 m) ?_ (by rw [wt_axis,idx_right])
    apply MvPolynomial.mem_support_iff.mpr
    change entry P 0 m ≠ 0
    rw [← slice_coeff,coeff_zero_eq_eval_zero,ht]
    exact one_ne_zero
  refine ⟨hp,ht,_,_,by rw [eval_pow,ht,one_pow]; exact one_ne_zero,g,?_⟩
  have hv := h.cross (a := 1) (b := 1) (D := slice P m^n) (S := S) (by simpa using g) hP
  rw [map_one,one_mul,he] at hv
  apply mul_left_cancel₀ ha
  linear_combination -hv

theorem move (h : Poly P (y K^d*Q) m W) (hz : Below P Q m d)
    (hm : 0 < m) (p : K[X]) :
    Poly (subst (x K) (moveY p) P) (y K^d*subst (x K) (moveY p) Q) m W := by
  obtain ⟨A,R,hA,g,he⟩ := h.data
  obtain ⟨B,S,hB,hr,hs⟩ := translated_fraction g hz hm p
  apply represent hr (mul_ne_zero (fun ht => hA (by rw [ht,eval_zero])) hB)
    (h.height.subst (bound_x _ _) (bound_moveY _)) (by rw [h.height.slice_moveY,h.origin]) hm
  rw [hs,h.height.slice_moveY,he]
  ring

theorem below_of_zero (h : Poly P (y K^d*Q) m 0) (hz : Below P Q m d) :
    Below P Q m (d+1) := by
  obtain ⟨A,R,hA,g,he⟩ := h.data
  exact hz.succ ⟨A,R,fun ha => hA (by rw [ha,eval_zero]),g,by rw [he,mul_zero]⟩

/-- With lower moments zero, a nonmonic column still gives a polynomial
moment provided every extra horizontal place is light enough. -/
theorem column [CharZero K] [IsAlgClosed K]
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : (slice P m).eval 0 = 1)
    (hz : Below P Q m d) (hd : ∀ z : K, z ≠ 0 → (d+1)*(slice P m).rootMultiplicity z < m)
    (p : K[X]) (hU : scaleY (X^u) (subst (x K) (moveY p) P) = x K^E*U)
    (hV : scaleY (X^u) (subst (x K) (moveY p) Q) = x K^F*V)
    (hj : Keller U V) : ∃ W, Poly P (y K^d*Q) m W := by
  classical
  obtain ⟨_,hq⟩ := bound_exists (y K^d*Q) (axis 1)
  obtain ⟨n,R,g⟩ := fraction hp hm hq
  let A := slice P m^n
  have hA : A.eval 0 ≠ 0 := by unfold A; rw [eval_pow,ha,one_pow]; exact one_ne_zero
  suffices hv : A*slice P m ∣ slice R (m-1) by
    obtain ⟨W,he⟩ := hv
    exact ⟨W,hp,ha,A,R,hA,g,he⟩
  by_cases hr : slice R (m-1) = 0
  · rw [hr]; exact dvd_zero _
  have hn : slice P m ≠ 0 := fun he => zero_ne_one (by rw [← ha,he,eval_zero])
  have hAn : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  obtain ⟨B,S,hB,hS,hs⟩ := translated_fraction (A := A) g hz hm p
  have hc : scaleY (X^u) (y K^d*subst (x K) (moveY p) Q) = x K^(u*d+F)*(y K^d*V) := by
    rw [map_mul,hV,map_pow,show scaleY (X^u) (y K) = x K^u*y K by
      rw [scaleY,subst_y,map_pow,along_X],mul_pow,← pow_mul,pow_add]
    ring
  have h' := hS.scale hU hc
  have hv : Bound (axis 1) U m := by
    apply horizontal_bound
    intro j hj
    have he := congrArg (fun P => slice P j) hU
    rw [slice_scaleY,slice_x_pow_mul,(hp.subst (bound_x _ _) (bound_moveY p)).slice_zero hj,
      mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  have he := congrArg (fun P => slice P m) hU
  rw [slice_scaleY,hp.slice_moveY,slice_x_pow_mul,← pow_mul] at he
  have ht : slice U m ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hn he
  have hl : slice (scaleY (X^u) S) (m-1) = X^(u*(m-1))*(B*slice R (m-1)) :=
    by rw [slice_scaleY,hs,← pow_mul]
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (mul_ne_zero hAn hn)
  apply Multiset.le_iff_count.mpr
  intro z
  rw [count_roots,count_roots,rootMultiplicity_mul (mul_ne_zero hAn hn)]
  by_cases h0 : z = 0
  · rw [h0,rootMultiplicity_eq_zero (show ¬ A.IsRoot 0 from hA),
      rootMultiplicity_eq_zero (show ¬ (slice P m).IsRoot 0 from ha.trans_ne one_ne_zero)]
    exact Nat.zero_le _
  have he' := congrArg (rootMultiplicity z) he
  rw [X_order hn h0,X_order ht h0] at he'
  have hd' := hd z h0
  rw [he'] at hd'
  have hD := mul_ne_zero (mul_ne_zero (mul_ne_zero hAn hB) (pow_ne_zero (u*d+F) X_ne_zero)) ht
  have hb := finite h' (Below.scale (Below.move hz hm p) hU hV) hv ((translateX_keller z).comp hj) hD
    (by rw [hl]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero hB hr))
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hd')
  have hu : (A*B*X^(u*d+F)*slice U m).rootMultiplicity z ≤
      (slice (scaleY (X^u) S) (m-1)).rootMultiplicity z := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_right m hlt
    rw [Nat.succ_mul] at hh
    omega
  rw [rootMultiplicity_mul hD,mul_comm (A*B),X_order (mul_ne_zero hAn hB) h0,
    rootMultiplicity_mul (mul_ne_zero hAn hB),hl,X_order (mul_ne_zero hB hr) h0,
    rootMultiplicity_mul (mul_ne_zero hB hr),← he'] at hu
  omega

end J2.MomentOrder
