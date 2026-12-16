module

public import J2.NineTwelve.Fifth

/-! # The constant terms separate the two terminal angles -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable {r : K}

open Eightfold.Angle

theorem slope_obstruction (h : System a b t d e u r) (hn : r ≠ 0) :
    2*(b*t^2+d^2+2*e*t)+t*(b*t+e) ≠ 0 := by
  intro hz
  obtain ⟨ht,hd⟩ := h.nonzero hn
  obtain ⟨l,hl⟩ : ∃ l : K, d = -l*t :=
    ⟨-(d/t),by rw [neg_neg,div_mul_cancel₀ _ ht]⟩
  have hn' : l ≠ 0 := by intro hz; simp [hz,hd] at hl
  subst d
  obtain ⟨a,rfl⟩ : _ ∣ a := (isUnit_iff_ne_zero.mpr hn').dvd
  obtain ⟨b,rfl⟩ : _ ∣ b := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hn')).dvd
  obtain ⟨t,rfl⟩ : _ ∣ t := (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hn')).dvd
  have ht' := right_ne_zero_of_mul ht
  obtain ⟨q,rfl⟩ : _ ∣ e := (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 5 hn') ht')).dvd
  rw [show -l*(l^3*t) = -(l^4)*t by ring] at h hz
  obtain ⟨hnorm,he⟩ := normalize h hn' ht'
  obtain ⟨_,hq,hb⟩ := hnorm.labels ht'
  have hm : 3*b+2+5*q = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 8 hn') (pow_ne_zero 2 ht'))
    linear_combination hz
  have hq' : 4*q+7 = 0 := by linear_combination 3*hb-hm
  have : (277:K) = 0 := by linear_combination 16*hq-(36*q+141)*hq'
  norm_num at this

theorem endpoint (h : EndForm 2 3 k 3 f g u r) (hn : r ≠ 0) (hk : ¬ 3 ∣ 2*k) :
    g.eval 0 ≠ 0 ∧ (8*(g.eval 0)^2 = w*r ↔ 8*r = 9*w*f.coeff 1^2) := by
  have he := congrArg (eval (0:K)) h.eqn
  have h₀ := h.first 0 (by omega) (by simpa using hk)
  have hh : -3*f.coeff 1*g.eval 0 = r := by
    norm_num [← coeff_zero_eq_eval_zero,h₀,coeff_derivative] at he
    rw [← coeff_zero_eq_eval_zero]
    linear_combination he
  have hg : g.eval 0 ≠ 0 := by intro hz; simp [hz,hn.symm] at hh
  have hf : f.coeff 1 ≠ 0 := by intro hz; simp [hz,hn.symm] at hh
  refine ⟨hg,?_⟩
  rw [← hh]
  constructor
  · intro hz
    apply mul_left_cancel₀ hg
    linear_combination -3*f.coeff 1*hz
  intro hz
  apply mul_left_cancel₀ hf
  linear_combination -g.eval 0*hz/3

theorem eight_test (h : EndForm 2 3 8 3 f g u r) (hu : u ≠ 0) (hn : r ≠ 0)
    (hd : L.degree < 16) (hv : L.coeff 15 = w*f.coeff 16) (hh : f ∣ g-L) :
    g.eval 0 ≠ 0 ∧ 8*(g.eval 0)^2 ≠ w*r := by
  obtain ⟨hg,he⟩ := endpoint (w := w) h hn (by decide)
  refine ⟨hg,fun hz => ?_⟩
  have hr := he.mp hz
  obtain ⟨a,b,t,d,e,ha⟩ := representation h hu
  obtain ⟨rfl,hs⟩ := Eightfold.Angle.value h hu ha hd hv hh
  have hf : f.coeff 1 = u^2*(2*b*t+2*e) := by
    rw [ha]
    simp only [form,coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num
  rw [hf] at hr
  have hl : b*t+e ≠ 0 := by intro hz; have := hs.last; simp [hz,hn] at this
  apply slope_obstruction hs hn
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 hu) hl)
  linear_combination (8*hs.last-hr)/36

theorem five_test (h : EndForm 2 3 5 3 f g u (3*J)) (hj : J ≠ 0)
    (hd : L.degree < 10) (hv : L.coeff 9 = w*f.coeff 10) (hh : f ∣ g-L) :
    g.eval 0 ≠ 0 ∧ 8*(g.eval 0)^2 = -w*(3*J) := by
  obtain ⟨hg,he⟩ := endpoint (w := -w) h (by simp [hj]) (by decide)
  obtain ⟨ha,hb⟩ := TwoNinetyFour.amplitude_pair (J := 2*J)
    (by rw [show 3*(2*J)/2 = 3*J by ring]; exact h) (by simp [hj]) hd hv hh
  refine ⟨hg,he.mpr ?_⟩
  linear_combination 12*ha+3*w*hb

end J2.NineTwelve
