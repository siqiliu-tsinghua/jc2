module

public import J2.SevenTen.Determinants
public import J2.SevenTen.Formal
public import J2.GD.Jet.Linear

/-! # Reading the two variations of a fifth root through order 35 -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

/-- First and doubled second variations of the normalized fifth root. -/
def u (H k : K[X]) := flow 11 1 10 110 H k
def v (H G k : K[X]) := flow 11 0 119 110 H (u H k) + flow 10 1 10 219 G k

theorem first_power (H k : K[X]) :
    flow 11 5 50 110 H (k^5) = 5*k^4*u H k := by
  unfold u flow axisY GD.radial
  rw [derivative_pow,C_eq_natCast]
  norm_num
  ring

theorem second_power (H G k : K[X]) :
    flow 11 4 159 110 H (5*k^4*u H k) + flow 10 5 50 219 G (k^5) =
      5*k^4*v H G k + 20*k^3*u H k^2 := by
  unfold v
  generalize he : u H k = U
  simp only [flow,axisY,GD.radial,derivative_mul,derivative_ofNat,
    derivative_pow,C_eq_natCast,zero_mul,zero_add]
  unfold u flow axisY GD.radial at he
  norm_num at he ⊢
  linear_combination 20*k^3*U*he

theorem axis_agree (d : ℕ) (h : Agree n f g) :
    Agree n (axisY d f) (axisY d g) :=
  ((Agree.refl _).mul h).sub ((Agree.refl _).mul h.radial)

theorem flow_agree (m r d l : ℕ) (hh : Agree n H G) (hp : Agree n f g) :
    Agree n (flow m r d l H f) (flow m r d l G g) :=
  (((Agree.refl _).mul hh).mul (axis_agree d hp)).sub
    (((Agree.refl _).mul (axis_agree l hh)).mul hp)

theorem cancel {p : K[X]} (h : Agree n (p*f) (p*g)) (hp : p.eval 0 ≠ 0) :
    Agree n f g := by
  unfold Agree at *
  rw [← mul_sub] at h
  exact (xpow_cancel hp).mp h

theorem gain (h : Agree n f g) (hd : X^m ∣ k) (hq : q ≤ n+m) :
    Agree q (f*k) (g*k) := by
  rw [Agree,← sub_mul]
  exact xpow_mul h hd hq

theorem axis_zero (d : ℕ) (h : X^n ∣ f) : X^n ∣ axisY d f :=
  dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (radial_dvd h) _)

theorem Effects.read1 (s : Effects f g e b d w H G) (hf : Agree 36 f (k^5)) :
    Agree 36 e (5*k^4*u H k) := by
  rw [s.small,← first_power]
  exact flow_agree _ _ _ _ (Agree.refl _) hf

theorem Effects.read2 (s : Effects f g e b d w H G) (hf : Agree 36 f (k^5)) :
    Agree 36 (2*d) (5*k^4*v H G k+20*k^3*u H k^2) := by
  rw [s.small2,← second_power]
  exact (flow_agree _ _ _ _ (Agree.refl _) (s.read1 hf)).add
    (flow_agree _ _ _ _ (Agree.refl _) hf)

theorem Effects.orders [CharZero K] (s : Effects f g e b d w H G)
    (h : Angle f g e b d w J) (hf : Agree 36 f (k^5)) (hk : k.eval 0 = 1) :
    X^16 ∣ u H k ∧ X^31 ∣ v H G k := by
  have hn : (5*k^4).eval 0 ≠ 0 := by simp [hk]
  have hu := (xpow_cancel hn).mp (((s.read1 hf).symm.lower (by decide : 16 ≤ 36)).dvd h.ve)
  have hv := ((s.read2 hf).symm.lower (by decide : 31 ≤ 36)).dvd (dvd_mul_of_dvd_right h.vd _)
  have hh : X^31 ∣ 20*k^3*u H k^2 :=
    dvd_mul_of_dvd_right (xpow_pow hu (by decide)) _
  exact ⟨hu,(xpow_cancel hn).mp ((dvd_add_left hh).mp hv)⟩

end J2.SevenTen.Grid
