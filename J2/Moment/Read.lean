module

public import J2.Moment.Turn
public import J2.Residue.Polynomial

/-! # Two successive negative coefficients and their translation law -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R L Z : Plane K} {m n M N d e : ℕ}
    {a b : Polynomial K}

structure Mark (P Q : Plane K) (m : ℕ) (a : Polynomial K) : Prop where
  height : Bound (axis 1) P m
  data : ∃ L, Low (Q-P*L) m ∧ slice (Q-P*L) (m-1) = slice P m*a

theorem Mark.poly (h : Mark P Q m a) (he : border P = Polynomial.X^m) :
    Poly P Q m a := by
  obtain ⟨L,hl,ht⟩ := h.data
  refine ⟨h.height,by rw [slice_border,he,Polynomial.coeff_X_pow_self],
    1,_,by simp,⟨hl,L,by simp⟩,by rw [one_mul,ht]⟩

theorem peel (P : Plane K) : ∃ L, P = y K*L+along (slice P 0) := by
  have h : border (subst (y K) (x K) P) = slice P 0 := by
    ext j
    rw [slice_coeff,← coeffX_coeff,border_coeff]
    exact (slice_coeff (subst (y K) (x K) P) 0 j).symm
  have hs : border (subst (y K) (x K) (P-along (slice P 0))) = 0 := by
    rw [map_sub,map_sub,h,sub_eq_zero]
    have ht (p : Polynomial K) : subst (y K) (x K) (along p) = vertical p := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
      | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [ht,border_vertical]
  obtain ⟨L,hl⟩ := x_dvd hs
  have he := congrArg (subst (y K) (x K)) hl
  rw [subst_subst,subst_y,subst_x,subst_id,map_mul,subst_x] at he
  exact ⟨_,sub_eq_iff_eq_add.mp he⟩

theorem extract (hp : Bound (axis 1) P m) (hm : 0 < m)
    (h : Low (y K*Q-P*Z) m) :
    ∃ L, Low (Q-P*L) m ∧ slice (Q-P*L) (m-1) = slice P m*slice Z 0 ∧
      ∀ j, slice L j = slice Z (j+1) := by
  obtain ⟨L,hL⟩ := peel Z
  have he : y K*(Q-P*L) = (y K*Q-P*Z)+along (slice Z 0)*P :=
    by linear_combination P*hL
  have hv : Bound (axis 1) (y K*(Q-P*L)) m := by
    rw [he]
    exact (h.mono (by omega)).add (((along_bound _).mul hp).mono (by omega))
  refine ⟨L,low_iff.mpr (fun j hj => ?_),?_,?_⟩
  · rw [← slice_y_mul,hv.slice_zero (by omega)]
  · rw [← slice_y_mul, Nat.sub_add_cancel hm,he,slice_add,h.slice_zero (by omega),zero_add,
      slice_along_mul,mul_comm]
  · intro j
    have hh := congrArg (fun U => slice U (j+1)) hL
    simpa [slice_add,slice_along,slice_y_mul] using hh.symm

theorem read (hp : Box P m M) (hq : Box Q n N) (hz : Box Z d e) (hm : 0 < m)
    (hi : m+d = 2+n) (hj : M+e = 6+N) (he : x K^(d+1) ∣ y K^6*Q-P*Z) :
    Mark (turn m M P) (turn n N Q) m (slice (turn d e Z) 1) ∧
    Mark (turn m M P) (y K*turn n N Q) m (slice (turn d e Z) 0) := by
  have hl := turn_low he (by omega : m+d+1 = d+1+m) hm (M+e)
  have hy : Box (y K^6) 2 6 :=
    ⟨((bound_y _ _).pow _).mono (by decide),(bound_y_pow _ _)⟩
  rw [map_sub,hp.turn_mul hz,hi,hj,hy.turn_mul hq,turn_y,pow_two,mul_assoc] at hl
  have hu := (turn_bound m M P).right
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,_⟩ := extract hu hm hL
  exact ⟨⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

def move (G : Polynomial K) : Plane K →ₐ[K] Plane K := subst (x K) (moveY G)

theorem Mark.shift (h : Mark P Q m a) (hm : 0 < m) (G : Polynomial K) :
    Mark (Moment.move G P) (Moment.move G Q) m a := by
  obtain ⟨L,hL,he⟩ := h.data
  have hl : Bound (axis 1) (Q-P*L) (↑(m-1:ℕ)) :=
    hL.mono (by omega)
  refine ⟨h.height.subst (bound_x _ _) (bound_moveY _),Moment.move G L,?_,?_⟩
  · rw [← map_mul,← map_sub]
    exact hL.subst (bound_x _ _) (bound_moveY _)
  · rw [← map_mul,← map_sub, Moment.move,hl.slice_moveY,h.height.slice_moveY,he]

theorem Mark.next (h : Mark P Q m a) (k : Mark P (y K*Q) m b)
    (hm : 0 < m) (G : Polynomial K) :
    Mark (move G P) (y K*move G Q) m (b+G*a) := by
  obtain ⟨L,hL,h₁⟩ := (h.shift hm G).data
  obtain ⟨T,hT,h₂⟩ := (k.shift hm G).data
  have he : y K*move G Q-move G P*(T+along G*L) =
      move G (y K*Q)-move G P*T + along G*(move G Q-move G P*L) := by
    rw [map_mul,move,subst_y,moveY]; ring
  refine ⟨(h.shift hm G).height,T+along G*L,?_,?_⟩
  · rw [he]
    exact hT.add (((along_bound _).mul hL).mono (by omega))
  · rw [he,slice_add,slice_along_mul,h₁,h₂]; ring

end J2.Moment
