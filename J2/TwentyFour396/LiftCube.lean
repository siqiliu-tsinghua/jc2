module

public import J2.TwentyFour396.JetCube

/-! # Polynomial lifting of the cube root through both simple sites -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c A B w b : K} {n : ℕ}

theorem move_border (c A B : K) (P : Plane K) :
    border (move c A B P) = (border P).comp (X+C c) := by
  rw [move,border_subst]
  simp [walk]

theorem move_dvd (h : x K^n ∣ P-Q^3) (c A B : K) :
    x K^n ∣ move c A B P-(move c A B Q)^3 := by
  simpa only [move,map_sub,map_pow,subst_x] using map_dvd (move c A B) h

theorem joint_pair (hw : w ≠ 1) :
    joint (1-w)⁻¹ = C (1-w)⁻¹*((X-C (-1))*(X-C (w-1))) := by
  have hc : C (1-w)⁻¹*(1-C w) = (1 : K[X]) := by
    rw [← map_one (C : K →+* K[X]),← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hw.symm)]
  simp only [joint,map_add,map_sub,map_neg,map_one]
  linear_combination -(1+X)*hc

theorem joint_simple_left (hw : w ≠ 1) (hn : w ≠ 0) :
    Simple ((joint (1-w)⁻¹).comp (X+C (-1))) := by
  rw [joint_pair hw]
  refine ⟨C (1-w)⁻¹*(X-C w),?_,?_⟩
  · simp only [mul_comp,C_comp,sub_comp,X_comp,map_neg,map_sub,map_one,neg_comp,one_comp]
    ring
  · simp [sub_ne_zero.mpr hw.symm,hn]

theorem joint_simple_right (hw : w ≠ 1) (hn : w ≠ 0) :
    Simple ((joint (1-w)⁻¹).comp (X+C (w-1))) := by
  rw [joint_pair hw]
  refine ⟨C (1-w)⁻¹*(X+C w),?_,?_⟩
  · simp only [mul_comp,C_comp,sub_comp,X_comp,map_neg,map_sub,map_one,neg_comp,one_comp]
    ring
  · simp [sub_ne_zero.mpr hw.symm,hn]

theorem join_sites {p : K[X]} (hw : w ≠ 1) (hn : w ≠ 0)
    (hl : (X-C (-1))^2 ∣ p) (hr : (X-C (w-1))^2 ∣ p) :
    joint (1-w)⁻¹^2 ∣ p := by
  have hne : (-1 : K) ≠ w-1 := by intro he; apply hn; linear_combination -he
  have hc : IsCoprime ((X-C (-1))^2) ((X-C (w-1))^2) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  rw [joint_pair hw,mul_pow,mul_pow]
  have hu : IsUnit (C (1-w)⁻¹ : K[X]) :=
    (inv_ne_zero (sub_ne_zero.mpr hw.symm)).isUnit.map C
  rw [← one_mul p]
  exact mul_dvd_mul (hu.pow 2).dvd (hc.mul_dvd hl hr)

theorem coeffX_lead (R : Plane K) (n : ℕ) :
    coeffX (x K^n*R) n = border R := by
  simpa using coeffX_pad R n 0

variable [CharZero K]

theorem residual_at (hp : Bound light (move c A B P) (-24))
    (hs : Simple ((border Q).comp (X+C c))) (hd : x K^n ∣ P-Q^3)
    (hn : 0 < n) (hn' : n < 6) :
    (X-C c)^2 ∣ coeffX (P-Q^3) n := by
  have hs' : Simple (border (move c A B Q)) := by rwa [move_border]
  have hy := cube_dvd hp hs' (move_dvd hd c A B) hn hn'
  have hh : X^2 ∣ coeffX (move c A B (P-Q^3)) n := by
    rw [map_sub,map_pow,coeffX_sub]
    exact dvd_sub (light_dvd hp (by omega)) hy
  obtain ⟨R,hr⟩ := hd
  rw [hr,map_mul,map_pow,show move c A B (x K) = x K from subst_x _ _,
    coeffX_lead,move_border] at hh
  rw [hr,coeffX_lead]
  obtain ⟨p,hp⟩ := hh
  refine ⟨p.comp (X-C c),?_⟩
  have ht := congrArg (fun q : K[X] => q.comp (X-C c)) hp
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at ht
  exact ht

theorem next_cube (hn : 0 < n) (hd : x K^n ∣ P-Q^3)
    (he : border Q^2 ∣ coeffX (P-Q^3) n) :
    ∃ U, border U = border Q ∧ x K^(n+1) ∣ P-U^3 := by
  obtain ⟨V,hv⟩ := hd
  rw [hv,coeffX_lead] at he
  obtain ⟨p,hp⟩ := he
  let R := vertical (C (3:K)⁻¹*p)
  have hb : 3*border R = p := by
    rw [show border R = _ from border_vertical _,← mul_assoc,
      show (3:K[X]) = C 3 by rw [map_ofNat],← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  refine ⟨Q+x K^n*R,by simp [hn.ne'],?_⟩
  let W := V-3*Q^2*R-3*Q*x K^n*R^2-(x K^n)^2*R^3
  have hw : border W = 0 := by
    simp only [W,map_sub,map_mul,map_pow,map_ofNat,border_x,zero_pow hn.ne',hp,← hb]
    ring
  have hdiv := mul_dvd_mul (dvd_refl (x K^n)) (x_dvd hw)
  rw [pow_succ,show P-(Q+x K^n*R)^3 = x K^n*W by unfold W; linear_combination hv]
  exact hdiv

theorem build_cube {a b d e : K} (hw : w ≠ 1) (hz : w ≠ 0)
    (ht : border P = joint (1-w)⁻¹^3)
    (hl : Bound light (move (-1) a b P) (-24))
    (hr : Bound light (move (w-1) d e P) (-24)) (hn : n < 6) :
    ∃ Q, border Q = joint (1-w)⁻¹ ∧ x K^(n+1) ∣ P-Q^3 := by
  induction n with
  | zero =>
    refine ⟨vertical _,border_vertical _,?_⟩
    rw [zero_add,pow_one]
    exact x_dvd (by rw [map_sub,map_pow,border_vertical,ht,sub_self])
  | succ n ih =>
    obtain ⟨Q,hq,hd⟩ := ih (by omega)
    have he : border Q^2 ∣ coeffX (P-Q^3) (n+1) := by
      rw [hq]
      apply join_sites hw hz
      · exact residual_at hl (by rw [hq]; exact joint_simple_left hw hz) hd (by omega) hn
      · exact residual_at hr (by rw [hq]; exact joint_simple_right hw hz) hd (by omega) hn
    obtain ⟨U,hu,hv⟩ := next_cube (by omega) hd he
    exact ⟨U,hu.trans hq,hv⟩

end J2.TwentyFour396
