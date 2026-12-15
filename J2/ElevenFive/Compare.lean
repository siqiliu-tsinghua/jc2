module

public import J2.ElevenFive.Pivot
public import J2.ElevenFive.Model

/-! # The six coefficients of the last remainder are necessary conditions -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good

variable {R S : Type*} [CommRing R] [CommRing S]
    {f g p N Z W : R[X]} {c d a b : R} {i j k m n : ℕ}

variable {P L U V Y : R[X]}

structure Candidate (f P L U V Y : R[X]) (u a c d : R) : Prop where
  dn : L.natDegree ≤ 25
  dw : V.natDegree ≤ 26
  dy : Y.natDegree ≤ 5
  n₀ : L.coeff 0 = u
  n₂₅ : L.coeff 25 = a
  first : -bracket 7 3 f L = 7*(X^25*P)
  low : Agree 8 (obstruction f P U c d) 0
  remainder : X^33 ∣ right f P L c - (X^25*U + f*V) - X^27*Y

theorem unique_last (h : System f p N Z W c d)
    (hv : V.natDegree ≤ 26) (hy : Y.natDegree ≤ 5) (hu : X^8 ∣ Z-U)
    (he : X^33 ∣ right f p N c - (X^25*U + f*V) - X^27*Y) :
    W = V ∧ Y = 0 := by
  have hc : X^33 ∣ f*(W-V)-X^27*Y := by
    have ht : X^33 ∣ X^25*(Z-U) := by
      rw [show 33 = 25+8 by decide,pow_add]
      exact mul_dvd_mul_left _ hu
    rw [← h.center] at he
    convert dvd_sub he ht using 1
    ring
  have hh : X^27 ∣ f*(W-V) :=
    (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (by decide : 27 ≤ 33)).trans hc)
  have hw := eq_of_precision (k := 27) (Nat.lt_succ_of_le h.dw) (Nat.lt_succ_of_le hv)
    (first_unit h.f0 hh)
  rw [hw,sub_self,mul_zero,zero_sub,dvd_neg] at hc
  have hf := cancel_Xpow (i := 6) (j := 27) hc
  exact ⟨hw,eq_of_precision (k := 6) (by omega) (by simp) (by rwa [sub_zero])⟩

variable [CharP R 29]

theorem System.compare (h : System f p N Z W c d)
    (r : Candidate f P L U V Y (N.coeff 0) (N.coeff 25) c d) :
    N = L ∧ p = P ∧ X^8 ∣ Z-U ∧ W = V ∧ Y = 0 := by
  obtain ⟨rfl,rfl⟩ := unique_first h.f0 r.n₀.symm r.n₂₅.symm h.dn r.dn h.first r.first
  have hz := unique_second h.f0 h.low r.low
  exact ⟨rfl,rfl,hz,unique_last h r.dw r.dy hz r.remainder⟩

theorem System.active (h : System f p N Z W c d) (he : Active p N Z W c d) :
    N.coeff 0 ≠ 0 ∨ N.coeff 25 ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
  by_contra! h₀
  obtain ⟨hu,hv,rfl,rfl⟩ := h₀
  have ha : Candidate f 0 0 0 0 0 (N.coeff 0) (N.coeff 25) 0 0 := by
    constructor <;> simp [bracket,obstruction,Agree,hu,hv,right]
  obtain ⟨rfl,rfl,hz,rfl,-⟩ := h.compare ha
  have hi := h.center
  simp [right] at hi
  have hz' : Z = 0 := by
    ext i
    rw [← coeff_X_pow_mul Z 25 i,hi,coeff_zero,coeff_zero]
  simp [Active,hz'] at he

end J2.ElevenFive
