module

public import J2.GD.Approximate

/-! # Short square and fourth roots at a terminal quintuple of type 4 to 5 -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g t u : Polynomial K}

/-- A linear fourth-root jet and a quadratic square-root jet determine the
same fourth-power prefix through the cubic term. -/
theorem fourth_prefix (h : Jet 1 4 3 f t) (k : Jet 1 2 4 f u)
    (ht : t.natDegree ≤ 1) (hu : u.natDegree ≤ 2) : X^4 ∣ f-t^4 := by
  have hj : Jet 1 2 3 f (t^2) := by
    refine ⟨by decide,h.base,by rw [eval_pow,h.value,one_pow],?_⟩
    rw [← pow_mul]
    exact h.agree
  have hv := (hj.compare k.value).mp (k.lower (by decide))
  have he : u = t^2 := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hv (by
    rw [natDegree_X_pow]
    apply (natDegree_sub_le ..).trans_lt
    rw [natDegree_pow]
    omega))
  have ha := k.agree
  rw [he,← pow_mul,pow_one] at ha
  exact dvd_sub_comm.mp ha

private def tangent (t f : Polynomial K) := 5*t*f-t^5

private def factor (t f : Polynomial K) :=
  256*f^3-113*f^2*t^4+18*f*t^8-t^12

omit [CharZero K] in
private theorem identity (t f : Polynomial K) :
    256*f^5-(tangent t f)^4 = factor t f*(f-t^4)^2 := by
  unfold tangent factor
  ring

/-- The first-order approximation to the 5/4 power already has the full
degree of the output. The remaining error has exactly twice the order. -/
theorem five45 (h : Jet 5 4 11 f g) (hf : f.natDegree = 5) (hg : g.natDegree ≤ 6)
    (ht : t.natDegree ≤ 1) (h₀ : t.eval 0 = 1) (hd : X^4 ∣ f-t^4) : False := by
  have ha : X^11 ∣ (4*g)^4-256*f^5 := by
    rw [show (4*g)^4-256*f^5 = 256*(g^4-f^5) by ring]
    exact dvd_mul_of_dvd_right h.agree _
  have hb : X^8 ∣ (4*g)^4-(tangent t f)^4 := by
    rw [← sub_add_sub_cancel _ (256*f^5),identity]
    apply dvd_add ((pow_dvd_pow X (by decide : 8 ≤ 11)).trans ha)
    have hu := pow_dvd_pow_of_dvd hd 2
    rw [← pow_mul] at hu
    exact dvd_mul_of_dvd_right hu _
  have he : 4*g = tangent t f := by
    let A := (4*g+tangent t f)*((4*g)^2+(tangent t f)^2)
    have hn : A.eval 0 ≠ 0 := by norm_num [A,tangent,h.base,h.value,h₀]
    rw [show (4*g)^4-(tangent t f)^4 = A*(4*g-tangent t f) by unfold A; ring] at hb
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt ((xpow_cancel hn).mp hb)
    rw [natDegree_X_pow]
    unfold tangent
    compute_degree
    all_goals omega
  rw [he] at ha
  have hu : (factor t f).eval 0 ≠ 0 := by norm_num [factor,h₀,h.base]
  have hv : X^11 ∣ (f-t^4)^2 := by
    apply (xpow_cancel hu).mp
    rw [← identity]
    exact dvd_sub_comm.mp ha
  have hw := eq_zero_of_dvd_of_natDegree_lt hv (by
    rw [natDegree_pow,natDegree_X_pow]
    have hi := natDegree_sub_le f (t^4)
    rw [natDegree_pow] at hi
    omega)
  have hh : f = t^4 := by simpa [sub_eq_zero] using hw
  rw [hh,natDegree_pow] at hf
  omega

end J2.GD
