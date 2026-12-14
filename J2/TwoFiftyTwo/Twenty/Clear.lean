module

public import J2.TwoFiftyTwo.Twenty.Frame
public import J2.Moment.Unit
public import J2.Moment.Estimate

/-! # Clearing successive moments with multipliers of degrees seven through nine -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open MvPolynomial Residue
open TwoTen.Ten (move)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {W T : Plane K} {i k : ℕ} {v : K}

def denom (k : ℕ) (B : K) := y K^k*(y K-C B)^7

theorem denom_box (k : ℕ) (B : K) : Moment.Box (denom k B) 0 (k+7) := by
  have h₀ : Bound (axis 0) (y K-C B) 0 := (bound_y _ _).sub (bound_C _ _)
  have h₁ : Bound (axis 1) (y K-C B) 1 :=
    (bound_y _ _).sub ((bound_C _ _).mono (by decide))
  constructor
  · exact (((bound_y _ _).pow k).mul (h₀.pow 7)).mono (by simp [axis])
  · exact (((bound_y _ _).pow k).mul (h₁.pow 7)).mono (by simp [axis])

theorem below {a b m N d : ℕ} (hv : Value P Q m N i v) (hm : 0 < m) (ha : 0 < a)
    (hb : 0 < b) (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-(d:ℤ))) (hi : b*i+a*(m-1) < d)
    (hn : a*m+d ≤ b*N) : v = 0 := by
  obtain ⟨U,T,h,hU,rfl⟩ := hv
  have hh := h.zoom hm hU ha hb hp hn
  have hd : x K^d ∣ zoom a b Q := ⟨_,zoom_eq hq⟩
  rw [← entry_zoom a hb]
  exact hh.cancel hi ((pow_dvd_pow _ hi).trans hd)

theorem Frame.heavy_zero (h : Frame P Q L B δ J) (hi : i < 8)
    (hv : Value (center B P) (center B (W*(denom k B*Q))) 14 32 i v) : v = 0 := by
  have hd : Bound (inward 1 2) (center B (denom k B)) (-7) := by
    rw [denom,map_mul,map_pow,map_pow,map_sub,center,subst_y,subst_C,add_sub_cancel_right]
    exact ((nonpos _ 1 2).mul ((bound_y _ _).pow 7)).mono (by decide)
  rw [map_mul,map_mul] at hv
  exact below (a := 1) (b := 2) (d := 28) hv (by decide) (by decide) (by decide)
    h.heavyP ((nonpos _ 1 2).mul (hd.mul h.heavyQ)) (by omega) (by decide)

theorem Frame.origin_zero (h : Frame P Q L B δ J) (hk : k ≤ 2) (hi : i < 6+k)
    (hv : Value (center 0 P) (center 0 (W*(denom k B*Q))) 4 32 i v) : v = 0 := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply,AlgHom.id_apply] at hv
  have ht := hv.shift (by decide) (by decide : 0 < 1) (-δ)
  have hd : Bound (inward 2 1) (move (-δ) (denom k B)) (-(k:ℤ)) := by
    have hy : Bound (inward 2 1) (shiftY 1 (-δ)) (-1) := by
      rw [shiftY,pow_one]
      exact ((bound_y _ _).mono (by decide)).add ((bound_x _ _).C_mul _)
    rw [denom,map_mul,map_pow,move,subst_y]
    exact ((hy.pow k).mul (nonpos _ 2 1)).mono (by simp)
  rw [map_mul,map_mul] at ht
  exact below (a := 2) (b := 1) (d := k+12) ht (by decide) (by decide) (by decide)
    h.zeroP (((nonpos _ 2 1).mul (hd.mul h.zeroQ)).mono (by simp)) (by omega) (by omega)

theorem Frame.quiet [CharZero K] [IsAlgClosed K] (h : Frame P Q L B δ J)
    (hk' : k ≤ 2) (hm : Moment.Model P U G 24 32) : Moment.Quiet U (along G*(denom k B*Q)) 24 (6+k) := by
  intro W T hr i hi
  rw [mul_left_comm W] at hr ⊢
  by_contra hn
  obtain ⟨a,n,H,R,hk,_,he,hp,hH,hn⟩ := (hm.piece hr).pole (by decide) (by omega : i < 32) hn
  by_cases ha : a = B
  · subst a
    rw [h.heavy_order] at he
    subst n
    exact hn (h.heavy_zero (by omega) ⟨_,_,hp,hH,rfl⟩)
  by_cases hz : a = 0
  · subst a
    rw [h.zero_order] at he
    subst n
    exact hn (h.origin_zero hk' hi ⟨_,_,hp,hH,rfl⟩)
  have hl := h.other_order hz ha
  have hj : Moment.Power P (W*(denom k B*Q)) 8 12 3 := by
    refine ⟨Q,12,1,by rw [pow_one]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _,rfl,
      _,h.eqn⟩
  have ht := Moment.weight hp hk hH (by omega) hn (hj.centered a) (by omega)
  interval_cases n <;> omega

theorem Frame.clear [CharZero K] [IsAlgClosed K] (h : Frame P Q L B δ J) (hk : k ≤ 2) :
    ∃ Z, Moment.Box Z (5+k) (19+k) ∧ x K^(6+k) ∣ denom k B*Q-P*Z := by
  obtain ⟨U,G,hm⟩ := Moment.model h.p.right h.top 32
  obtain ⟨Z,h₁,h₂,hz⟩ := hm.clear (by decide) (by omega : 6+k ≤ 32)
    ((denom_box k B).right.mul h.q.right) (h.quiet hk hm)
  exact ⟨Z,⟨h₂.mono (by omega),h₁.mono (by omega)⟩,hz⟩

end J2.TwoFiftyTwo.Twenty
