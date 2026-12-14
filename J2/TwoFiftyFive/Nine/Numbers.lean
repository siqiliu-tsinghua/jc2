module

public import J2.Transfer.Period

/-! # Two surviving widths for the first reverse split -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Poles

variable {u v m l r e s : ℕ}

theorem weights (hv : 0 < v) (he : u*s = 2*v)
    (hw : (v:ℤ)*40-u*m ≤ (v*2-r*(u:ℤ))*l) :
    40*(s:ℤ)-2*m ≤ (2*s-2*(r:ℤ))*l := by
  have h := Int.natCast_pos.mpr hv
  have he' : (u:ℤ)*s = 2*v := by exact_mod_cast he
  apply le_of_mul_le_mul_left _ h
  linear_combination (s:ℤ)*hw + ((m:ℤ)-r*l)*he'

theorem small_period (hr : r = 1 ∨ r = 2) (hm : m ≤ 10+20*r)
    (hd : 10 ∣ m) (hs : 0 < s) (ht : e < m) (hdv : s*10 ∣ m-e)
    (hl : l = e ∨ e+s*l ≤ m) (hw : 40*(s:ℤ)-2*m ≤ (2*s-2*(r:ℤ))*l)
    (hpos : 2*m < 40*s) :
    s = r+1 ∧ m = 10+20*r ∧ e = 10*r := by
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hdv
  have hu : s ≤ 5 := by omega
  rcases hr with rfl|rfl <;> interval_cases s <;> omega

theorem actual (hv : 0 < v) (hr : r = 1 ∨ r = 2) (hm : m ≤ 10+20*r)
    (hd : 10 ∣ m) (hs : 0 < s) (ht : e < m) (hdv : s*10 ∣ m-e)
    (hl : l = e ∨ e+s*l ≤ m) (he : u*s = 2*v) (hi : u*m < v*40)
    (hw : (v:ℤ)*40-u*m ≤ (v*2-r*(u:ℤ))*l) :
    m = 10+20*r ∧ e = 10*r ∧ u*(r+1) = 2*v := by
  have hh : 2*m < 40*s := by
    apply lt_of_mul_lt_mul_left _ hv.le
    rw [← mul_assoc,mul_comm v,← he,mul_right_comm u,← mul_assoc v]
    exact Nat.mul_lt_mul_of_pos_right hi hs
  obtain ⟨rfl,hm,he'⟩ := small_period hr hm hd hs ht hdv hl (weights hv he hw) hh
  exact ⟨hm,he',he⟩

end J2.TwoFiftyFive.Nine
