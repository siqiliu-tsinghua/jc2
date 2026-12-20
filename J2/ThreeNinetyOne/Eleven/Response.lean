module

public import J2.ThreeNinetyOne.Eleven.Lead

/-! # Two radial equations after correction by the squared half separation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

theorem response₂ (h : GD.theta 5 4 f g = C (-J)*X^49)
    (hs : pair 2 5 a g + pair 4 3 f b = 2*(C (-4*J*z)*X^51)) :
    op 7 12 f (wr f g a b + C (2*J*z)*X^51) =
      7*C J*X^49*(a+C (2*z)*(X^2*(GD.radial f-20*f))) := by
  norm_num [op,wr,pair,GD.theta,GD.radial,derivative_mul,derivative_pow,map_ofNat] at h hs ⊢
  linear_combination -7*a*h-4*f*hs

theorem response₃ (h : GD.theta 5 4 f g = C (-J)*X^49)
    (hs : pair 1 5 a g + pair 4 2 f b = -(3*(6*C u+8*C v*X)*(C (-4*J*z)*X^51))) :
    op 6 18 f (wr f g a b - C (24*J*v*z)*X^52) =
      6*C J*X^49*(a-C (48*u*z)*(X^2*f)-C (24*v*z)*(X^3*(GD.radial f-20*f))) := by
  norm_num [op,wr,pair,GD.theta,GD.radial,derivative_mul,derivative_pow,map_ofNat] at h hs ⊢
  linear_combination -6*a*h-4*f*hs

theorem compressed [CharZero K] {d k : ℕ}
    (hf : f.eval 0 ≠ 0) (hd : f.natDegree = 22)
    (hq : i+j = 49) (hw : m*22 < 4*(k+1)) (hv : j+d ≤ 22+k) (hp : p.natDegree ≤ d)
    (ht : op m i f t = (m:K[X])*C J*X^49*p) :
    ∃ w : K[X], w.natDegree ≤ k ∧ GD.theta m 4 f w = (m:K[X])*C J*X^j*p := by
  have hi : X^i ∣ op m i f t := by
    rw [ht]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨w,rfl⟩ := op_dvd hi hf (by omega)
  have he : GD.theta m 4 f w = (m:K[X])*C J*X^j*p := by
    apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=K)))
    rw [op_shift,op,add_sub_cancel_right,← hq,pow_add] at ht
    linear_combination ht
  refine ⟨w,?_,he⟩
  by_contra! h
  have hn : w ≠ 0 := ne_zero_of_natDegree_gt (by omega)
  have hn' : f ≠ 0 := fun hx => hf (by simp [hx])
  have hl := (GD.theta_degree (m:=m) (n:=4) hn' hn (by rw [hd]; omega)).2
  have hu : (GD.theta m 4 f w).natDegree ≤ j+d := by
    rw [he]
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) hp)
    have hh : ((m:K[X])*C J).natDegree = 0 := by
      rw [← C_eq_natCast,← map_mul,natDegree_C]
    rw [hh,natDegree_X_pow,zero_add]
  omega

theorem System.degrees (h : System f g a b p q t s β z J) :
    f.natDegree = 22 ∧ g.natDegree = 27 := by
  have ht := GD.theta_le 5 4 f g
  rw [h.top,natDegree_mul (C_ne_zero.mpr (neg_ne_zero.mpr h.jn))
    (pow_ne_zero _ X_ne_zero),natDegree_C,natDegree_X_pow] at ht
  have := h.df
  have := h.dg
  omega

theorem System.reduced [CharZero K] (h : System f g a b p q t s β z J) :
    ∃ (u v : K) (r l : K[X]), 43*β*u = -1 ∧ a = drift 24 4 u v f ∧
      r.natDegree ≤ 38 ∧ l.natDegree ≤ 33 ∧
      GD.theta 7 4 f r = 7*C J*X^37*corrected₂ f a p u v z ∧
      GD.theta 6 4 f l = 6*C J*X^31*corrected₃ f a p t u v z := by
  obtain ⟨u,v,d,hu,hw⟩ := h.tower
  obtain ⟨h₂,h₃⟩ := h.corrections u v
  have hs := response₂ h.top hw.two
  have ht := response₃ h.top hw.three
  rw [show (7:K[X]) = ((7:ℕ):K[X]) by norm_num] at hs
  rw [show (6:K[X]) = ((6:ℕ):K[X]) by norm_num] at ht
  obtain ⟨r,hr,he⟩ := compressed (j:=37) (k:=38) h.fn h.degrees.1
    (by decide) (by decide) (by decide) h₂ hs
  obtain ⟨l,hl,hv⟩ := compressed (j:=31) (k:=33) h.fn h.degrees.1
    (by decide) (by decide) (by decide) h₃ ht
  norm_num only at he hv
  exact ⟨u,v,r,l,hu,hw.left,hr,hl,he,hv⟩

end J2.ThreeNinetyOne.Eleven
