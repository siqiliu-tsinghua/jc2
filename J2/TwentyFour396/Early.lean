module

public import J2.TwentyFour396.Backward
import J2.Poles.DoubleHeight
import J2.Approx.Power
import J2.Local.Right

/-! # The two reverse orders and the first possible separation -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles

variable {K : Type*} [Field K] {Q : Plane K} {m a b : ℕ}

theorem Back.start (h : Back Q m) (hm : 0 < m) :
    Starts (reindex (dir 1 1) 108 1 Q) m := by
  obtain ⟨R,U,W,g,e,_,_⟩ := h
  exact g.starts hm e (by decide)

variable [CharZero K] [IsAlgClosed K]

theorem Back.edge72 (h : Back Q 72) (hp : Bound (dir 1 1) Q 108) :
    Bound (axis 0) Q 36 := by
  obtain ⟨R,U,W,g,e,t,s⟩ := h
  have ha := g.power_sharp (by decide) e (by decide) t s (by decide) (by decide) (by decide)
  change Bound (inward 1 1) (reindex (dir 1 1) 108 1 Q) (-72) at ha
  have hb := hp.invert_level.reverse_slope ha
  rw [hp.invert_twice] at hb
  exact hb

private theorem short_orders (hp : Bound (dir 1 1) Q 108) (ho : RightOrders Q 108 36)
    (hs : Starts (reindex (dir 1 1) 108 1 Q) 108)
    (ha : 0 < a) (hb : 0 < b) (hlt : 2*a < b)
    (hc : Nat.Coprime a b) (ht : Wide (front (reindex (dir 1 1) 108 1 Q) 108 a b))
    (hw : Bound (inward a b) (reindex (dir 1 1) 108 1 Q) (-((a:ℤ)*108))) (z : K) :
    (border (reindex (inward a b) (-((a:ℤ)*108)) 1
      (reindex (dir 1 1) 108 1 Q))).rootMultiplicity z ≤ 36 := by
  rw [hw.border_reindex]
  let F := faceCol (inward a b) (-((a:ℤ)*108)) (reindex (dir 1 1) 108 1 Q)
  have hd : F.natDegree = 108 := hs.front_degree ha hb
  have hn : F ≠ 0 := (hs.top hw).faceCol_ne (by simp [inward,hb.ne'])
  obtain ⟨hu,he⟩ := hp.reverse_face (hs.top hw) (by omega)
  have hdv (y : K) : 36 ∣ F.rootMultiplicity y := by
    unfold F
    norm_num at he hu
    rw [← he]
    exact ho.orders (by simp; omega) (by simp; omega) hu y
  have hg : Gaps 3 F := by
    apply no_half_gap
    simp only [inward,dir_zero,dir_one,neg_dvd,mul_neg,dvd_neg]
    intro h
    have := Int.le_of_dvd (by omega : 0 < 2*(a:ℤ)) h
    omega
  change F.rootMultiplicity z ≤ 36
  by_cases hz : z = 0
  · subst z
    have hx : F.rootMultiplicity 0 < F.natDegree := by
      refine (order_le_degree _ _).lt_of_ne ?_
      rw [hd]
      intro heq
      have := integer_of_full hs (by decide) ha hb hc ht hw (z := 0)
        (by norm_num; rw [hw.border_reindex]; exact heq)
      omega
    obtain ⟨y,_,hy,hm⟩ := hg.order_at_zero hn hx
    have := Nat.le_of_dvd hy (hdv y)
    omega
  have := hg.order_bound hz
  omega

set_option maxHeartbeats 600000 in
theorem Back.edge108 (h : Back Q 108) (hp : Bound (dir 1 1) Q 108)
    (ho : RightOrders Q 108 36) : Bound (dir 2 1) Q 108 := by
  have hs := h.start (by decide)
  obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := Residue.slope hs (by decide) (by decide : 0 < 72)
  suffices b ≤ 2*a by
    have hh := weaken hw hb (u := 1) (v := 2) (by omega)
    have hv := hp.invert_level.reverse_slope hh
    rw [hp.invert_twice] at hv
    exact hv
  by_contra! hlt
  obtain ⟨hc,ht'⟩ := ht (by omega)
  obtain ⟨R,U,W,g,e,t,s⟩ := h
  have hN := shift_precision (by decide : 37+2*72 < 512) hb hle
  have hi' : b*37+a*(108-1) < b*512-a*108 := by omega
  have g' := g.zoom (by decide) e ha hb hw (show a*108+(b*512-a*108) ≤ b*512 by omega)
  have hr : entry (Residue.zoom a b W) (b*37+a*(108-1)) (108-1) ≠ 0 := by
    rw [entry_zoom a hb]; exact t
  have s' := s.change (by decide) hle hw
  have hc' := shift_excess (by decide : (-1:ℤ)*(108:ℕ) ≤ (72:ℕ)) hle
  obtain ⟨z,l,U',W',hl,hk,hz,g'',he,hr'⟩ := g'.pole (by decide) hi' hr
  have hwt := g''.power_weight hl he hN hr' (s'.centered z) (less_count hc' hk)
  have hmax := short_orders hp ho hs ha hb hlt hc ht' hw z
  change (border (reindex (inward a b) (-((a:ℤ)*108)) 1 (reindex (dir 1 1) 108 1 Q))).rootMultiplicity z = l at hz
  rw [hz] at hmax
  rw [Nat.cast_sub hle] at hwt
  push_cast at hwt
  have heq : (b:ℤ)*72-a*108+(b*37+a*107)-b*108 = b-a := by ring
  norm_num at hwt
  rw [heq] at hwt
  have := mul_le_mul_of_nonneg_left (by omega : (l:ℤ) ≤ 36) (by omega : 0 ≤ (b:ℤ)-a)
  omega

end J2.TwentyFour396
