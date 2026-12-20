module

public import J2.ThreeNinetyOne.Eleven.Drive

/-! # The tails of the fifth, sixth and seventh powers at the multiple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]} {h d l r w : K[X]}

theorem left_theta_congr (hf : Agree n f g) (m : ℕ) (r : K[X]) :
    Agree n (theta m 4 f r) (theta m 4 g r) := by
  unfold theta
  exact ((Agree.refl (m:K[X])).mul (hf.radial.mul (.refl _))).sub
    ((Agree.refl _).mul (hf.mul (.refl _)))

theorem theta_root (h : K[X]) (m : ℕ) : theta m 4 (h^4) (h^m) = 0 := by
  cases m with
  | zero => simp [theta,GD.radial]
  | succ k =>
    rw [theta_eq,derivative_pow,derivative_pow,Nat.add_sub_cancel,pow_succ h k]
    norm_num [map_add,map_ofNat]
    ring

theorem System.fifth [CharZero K] (e : System f g a b p q t s β z J)
    (hh : h.eval 0 = β) (hf : Agree 49 f (h^4)) : Agree 49 g (h^5) := by
  have hd : X^49 ∣ theta 5 4 (h^4) g := by
    apply (left_theta_congr hf.symm 5 g).dvd
    rw [e.top]; exact dvd_mul_left _ _
  apply op_dvd (f:=h^4) (m:=5) (i:=0)
  · simpa [op,theta_sub,theta_root] using hd
  · simp [hh,e.nz]
  intro _
  simp [coeff_zero_eq_eval_zero,e.ge,hh]

def shifted (m i : ℕ) (h w : K[X]) :=
  h*(GD.radial w+(i:K[X])*w)-(m:K[X])*GD.radial h*w

theorem theta_shifted (h w : K[X]) (m i : ℕ) :
    theta m 4 (h^4) (X^i*w) = X^i*(-4*h^3*shifted m i h w) := by
  have ha := op_shift (m:=m) (i:=0) (h^4) w i
  simp only [op,Nat.cast_zero,mul_zero,zero_mul,add_zero] at ha
  rw [ha,theta,shifted]
  norm_num [GD.radial,derivative_pow,map_ofNat]
  ring

theorem homogeneous [CharZero K] (hh : h.eval 0 ≠ 0) (hr : X^i ∣ theta m 4 (h^4) r) :
    ∃ (c : K) (w : K[X]), r-C c*h^m = X^i*w := by
  have hc : X^i ∣ op m 0 (h^4) r := by simpa [op] using hr
  obtain ⟨c,hd⟩ := resonant (s:=h^m) hc (by simp [hh]) (by simp [hh])
    (by simp [op,theta_root])
  rw [pow_zero,one_mul] at hd
  exact ⟨c,hd⟩

structure Tail (m i k : ℕ) (h d : K[X]) (c : K) (w : K[X]) : Prop where
  eqn : Agree 12 (shifted m i h w) d
  values : ∀ j, k < i+j → w.coeff j = -c*(h^m).coeff (i+j)

theorem raw_tail [CharZero K] {b k : ℕ} (hh : h.eval 0 ≠ 0)
    (hf : Agree b f (h^4)) (hi : i+n ≤ b) (hk : r.natDegree ≤ k)
    (he : theta m 4 f r = X^i*l) :
    ∃ (c : K) (w : K[X]), Agree n (-4*h^3*shifted m i h w) l ∧
      ∀ j, k < i+j → w.coeff j = -c*(h^m).coeff (i+j) := by
  have ht := (left_theta_congr hf.symm m r).lower hi
  rw [he] at ht
  obtain ⟨c,w,hw⟩ := homogeneous hh
    ((ht.lower (by omega : i ≤ i+n)).dvd (dvd_mul_right _ _))
  refine ⟨c,w,?_,?_⟩
  · have hp : theta m 4 (h^4) r = X^i*(-4*h^3*shifted m i h w) := by
      rw [← theta_shifted,← hw,theta_sub,theta_scale,theta_root,mul_zero,sub_zero]
    rw [hp] at ht
    unfold Agree at ht ⊢
    rw [← mul_sub,pow_add] at ht
    exact (mul_dvd_mul_iff_left (pow_ne_zero i (X_ne_zero (R:=K)))).mp ht
  · intro j hj
    have hx := congrArg (fun u : K[X] => u.coeff (j+i)) hw
    rw [coeff_X_pow_mul,add_comm j,coeff_sub,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hk.trans_lt hj),zero_sub,← neg_mul] at hx
    exact hx.symm

theorem tail_of_equation [CharZero K] {k : ℕ} (hh : h.eval 0 ≠ 0)
    (hf : Agree 49 f (h^4)) (hi : i+12 ≤ 49) (hk : r.natDegree ≤ k)
    (he : theta m 4 f r = X^i*l) (hl : Agree 12 l (-4*h^3*d)) :
    ∃ (c : K) (w : K[X]), Tail m i k h d c w := by
  obtain ⟨c,w,hw,hc⟩ := raw_tail hh hf hi hk he
  refine ⟨c,w,?_,hc⟩
  have ha := hw.trans hl
  unfold Agree at ha
  rw [← mul_sub] at ha
  exact (xpow_cancel (by simp [hh])).mp ha

theorem System.tails [CharZero K] (e : System f g a b p q t s β z J) :
    ∃ (h : K[X]) (u v c c' : K) (w w' : K[X]),
      h.eval 0 = β ∧ Agree 49 f (h^4) ∧ Agree 49 g (h^5) ∧
      43*β*u = -1 ∧ a = drift 24 4 u v f ∧
      Tail 7 37 38 h (7*C J*drive₂ h (drift 6 1 u v h) u v z) c w ∧
      Tail 6 31 33 h (-6*C J*drive₃ h (drift 6 1 u v h) u v z) c' w' := by
  obtain ⟨h,hh,hf⟩ := fourth_root 49 (by decide) e.fe e.nz
  obtain ⟨u,v,r,l,hu,ha,hr,hl,he,he',_⟩ := e.sharp
  obtain ⟨h₂,h₃⟩ := e.driven hf ha rfl
  have hn : h.eval 0 ≠ 0 := by rw [hh]; exact e.nz
  rw [mul_comm _ (X^37),mul_assoc (X^_)] at he
  rw [mul_comm _ (X^31),mul_assoc (X^_)] at he'
  have h₂' := (Agree.refl (7*C J)).mul h₂
  have h₃' := (Agree.refl (6*C J)).mul h₃
  obtain ⟨c,w,hc⟩ := tail_of_equation hn hf (by decide : 37+12 ≤ 49) hr he
    (d:=7*C J*drive₂ h (drift 6 1 u v h) u v z) (by convert h₂' using 1; ring)
  obtain ⟨c',w',hc'⟩ := tail_of_equation hn hf (by decide : 31+12 ≤ 49) hl he'
    (d:=-6*C J*drive₃ h (drift 6 1 u v h) u v z) (by convert h₃' using 1; ring)
  exact ⟨h,u,v,c,c',w,w',hh,hf,e.fifth hh hf,hu,ha,hc,hc'⟩

end J2.ThreeNinetyOne.Eleven
