module

public import J2.Lower.Exact
public import J2.Lower.Primitive
public import J2.Lower.Stop
public import J2.Transfer.Mixed
public import J2.Local.GridTree

/-! # A Keller polynomial has no genuine face of normal (-1,1) and positive weight -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {w : Weight} {a : ℤ}

theorem Wide.row_gap (h : Wide H) (hh : IsWeightedHomogeneous w H a) (hw : 0 < w 1) :
    (row H).rootMultiplicity 0 < (row H).natDegree := by
  have he (d : Exponent) (hd : d ∈ H.support) :
      (row H).natTrailingDegree ≤ d 0 ∧ d 0 ≤ (row H).natDegree := by
    have hc := profile_mem hh (by decide : (0:Fin 2) ≠ 1) hw.ne' hd
    rw [profile_zero] at hc
    exact ⟨Polynomial.natTrailingDegree_le_of_ne_zero hc,Polynomial.le_natDegree_of_ne_zero hc⟩
  obtain ⟨m,hm,n,hn,hne⟩ := h
  have h₁ := he _ hm
  have h₂ := he _ hn
  have h₃ : m 0 ≠ n 0 := fun he => hne
    (exp_ext_weight (by decide : (0:Fin 2) ≠ 1) hw.ne'
      ((wt_eq_of_mem hh hm).trans (wt_eq_of_mem hh hn).symm) he)
  rw [row_order_zero]
  omega

theorem Bound.face_x_partial (hp : Bound w P a) :
    face w a (x K * pderiv 0 P) = x K * pderiv 0 (face w a P) := by
  have he := (bound_x K w).face_mul (hp.partial 0)
  rwa [show w 0 + (a-w 0) = a by omega,face_partial,
    show face w (w 0) (x K) = x K from
      (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same] at he

variable [CharZero K] [IsAlgClosed K]

theorem Keller.no_diagonal (h : Keller P Q) (hp : Top (mixed 1 1) P a) (ha : 0 < a)
    (hW : Wide (face (mixed 1 1) a P)) : False := by
  let w := mixed 1 1
  have hw : 0 < w 1 := by decide
  have hh := homogeneous_face w a P
  have hf := row_ne_top hw hh hp.ne
  obtain ⟨z,hz,hm⟩ := nonzero_order hf (hW.row_gap hh hw)
  have hr : Top w (x K*pderiv 0 P) a := by
    refine ⟨((bound_x K w).mul (hp.bound.partial 0)).mono (by unfold w; omega),?_⟩
    intro he
    rw [hp.bound.face_x_partial] at he
    have hd := congrArg row he
    rw [map_mul,row_x,row_deriv_x,map_zero] at hd
    exact (hW.row_positive hh hw).ne' (Polynomial.derivative_eq_zero.mp
      ((mul_eq_zero.mp hd).resolve_left Polynomial.X_ne_zero))
  obtain ⟨G,hG⟩ := h.potential
  obtain ⟨t,ht⟩ := top_exists w (nonzero_of_jac_ne (hG.symm ▸ hr.nonzero))
  have h₁ : Top w (C (1:K)) 0 := top_C w one_ne_zero
  obtain ⟨U,S,u,b,he,hu,hs,hu',hs',hJ,hS⟩ := stop_factor hp ha hr ht h₁
    (by rw [hG,map_one,one_mul]) (by
      rw [(isWeightedHomogeneous_C w (1:K)).weightedHomogeneousComponent_same,jac_C_right])
  rw [mixed_zero,mixed_one] at he
  rw [show u = b by omega] at hu
  have hc := row_cross hh hs
  rw [hS,map_zero,mul_zero,sub_eq_zero] at hc
  have hd := row_cross hh hu
  rw [hJ,hp.bound.face_x_partial,map_mul,map_mul,row_x,row_deriv_x] at hd
  apply not_exact ha hf (row_ne_top hw hu hu') (row_ne_top hw hs hs') hz hm hc
  simpa [w,mixed_one,mul_assoc] using hd

end J2
