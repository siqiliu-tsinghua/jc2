module

public import J2.SevenTen.Flow

/-! # Removing the iterated first variation from the second area equation -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

def step (i : ℕ) (H p : K[X]) :=
  11*H*axisY (119+109*i) p + i*axisY 110 H*p

theorem step_add (t : ℕ) (H p q : K[X]) :
    step t H (p+q) = step t H p + step t H q := by
  simp only [step,axisY,GD.radial,map_add]
  ring

set_option maxHeartbeats 1200000 in
/-- Infinitesimal preservation of the area equation by the first
variation. This is a polynomial identity in the reflected coordinate. -/
theorem transport (H p q : K[X]) (hi : i ≤ 5) (hj : j ≤ 7) :
    term (i+1) j (flow 11 (5-i) (50+109*i) 110 H p) q +
    term i (j+1) p (flow 11 (7-j) (70+109*j) 110 H q) =
    step (i+j) H (term i j p q) := by
  simp only [term,step,flow,axisY,GD.radial,map_sub,derivative_mul,derivative_natCast,
    derivative_ofNat,derivative_X,zero_mul,zero_add,sub_zero,one_mul,Nat.cast_sub hi,Nat.cast_sub hj]
  push_cast
  ring

theorem step_zero (H : K[X]) (t : ℕ) : step t H 0 = 0 := by
  simp [step,axisY,GD.radial]

theorem homogeneous (h : Area f g e b d w J) (he : e = flow 11 5 50 110 H f)
    (hb : b = flow 11 7 70 110 H g) :
    term 0 2 f (2*w-flow 11 6 179 110 H b) + term 2 0 (2*d-flow 11 4 159 110 H e) g = 0 := by
  have ht := congrArg (step 1 H) h.linear
  rw [step_add,step_zero] at ht
  have h₁ : term 1 1 e b + term 0 2 f (flow 11 6 179 110 H b) = step 1 H (term 0 1 f b) := by
    rw [he]
    exact transport H f b (by decide : 0 ≤ 5) (by decide : 1 ≤ 7)
  have h₂ : term 2 0 (flow 11 4 159 110 H e) g + term 1 1 e b = step 1 H (term 1 0 e g) := by
    rw [hb]
    exact transport H e g (by decide : 1 ≤ 5) (by decide : 0 ≤ 7)
  rw [← h₁,← h₂] at ht
  have hs := h.quadratic
  simp only [term,axisY,GD.radial,map_sub,derivative_mul,derivative_ofNat] at ht hs ⊢
  linear_combination 2*hs-ht

private theorem nat_bound (n : ℕ) (p : K[X]) :
    ((n:K[X])*p).natDegree ≤ p.natDegree := by
  rw [← C_eq_natCast]
  exact natDegree_C_mul_le ..

private theorem num_bound (n : ℕ) [n.AtLeastTwo] (p : K[X]) :
    (OfNat.ofNat n*p).natDegree ≤ p.natDegree := by
  exact_mod_cast nat_bound n p

theorem flow_le (m r d l : ℕ) (H p : K[X]) :
    (flow m r d l H p).natDegree ≤ H.natDegree+p.natDegree := by
  have hl (i : ℕ) (p : K[X]) : (axisY i p).natDegree ≤ p.natDegree := by
    apply (natDegree_sub_le ..).trans
    refine max_le ?_ ((num_bound ..).trans (GD.radial_le p))
    exact nat_bound ..
  unfold flow
  rw [mul_assoc,mul_assoc (r:K[X])]
  apply (natDegree_sub_le ..).trans
  exact max_le ((nat_bound ..).trans
    (natDegree_mul_le.trans (Nat.add_le_add_left (hl ..) _)))
    ((nat_bound ..).trans
    (natDegree_mul_le.trans (Nat.add_le_add_right (hl ..) _)))

theorem det_le (ha : f.natDegree+b.natDegree ≤ n) (hb : g.natDegree+e.natDegree ≤ n) :
    (det f g e b).natDegree ≤ n := by
  unfold det
  rw [mul_assoc,mul_assoc (7:K[X])]
  exact (natDegree_sub_le ..).trans (max_le
    ((num_bound ..).trans (natDegree_mul_le.trans ha))
    ((num_bound ..).trans (natDegree_mul_le.trans hb)))

structure Effects (f g e b d w H G : K[X]) : Prop where
  hdeg : H.natDegree ≤ 15
  gdeg : G.natDegree ≤ 31
  small : e = flow 11 5 50 110 H f
  large : b = flow 11 7 70 110 H g
  small2 : 2*d = flow 11 4 159 110 H e + flow 10 5 50 219 G f
  large2 : 2*w = flow 11 6 179 110 H b + flow 10 7 70 219 G g

theorem Angle.effects [CharZero K] (h : Angle f g e b d w J) :
    ∃ H G, Effects f g e b d w H G := by
  have hdf := h.df
  have hdg := h.dg
  have hde := h.de
  have hdb := h.db
  have hdd := h.dd
  have hdw := h.dw
  obtain ⟨H,hH,he,hb⟩ := recover (m := 11) (t := 0) (n := 15)
    h.head h.jn h.f0 rfl (by decide) h.linear (det_le (by omega) (by omega))
  have h₁ : (2*d-flow 11 4 159 110 H e).natDegree ≤ 38 :=
    (natDegree_sub_le ..).trans (max_le ((num_bound ..).trans hdd)
      ((flow_le ..).trans (by omega)))
  have h₂ : (2*w-flow 11 6 179 110 H b).natDegree ≤ 41 :=
    (natDegree_sub_le ..).trans (max_le ((num_bound ..).trans hdw)
      ((flow_le ..).trans (by omega)))
  obtain ⟨G,hG,hd,hw⟩ := recover (m := 10) (t := 1) (n := 31)
    h.head h.jn h.f0 rfl (by decide) (homogeneous h.toArea he hb)
    (det_le (by omega) (by omega))
  exact ⟨H,G,hH,hG,he,hb,sub_eq_iff_eq_add'.mp hd,sub_eq_iff_eq_add'.mp hw⟩

end J2.SevenTen.Grid
