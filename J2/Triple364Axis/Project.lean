module

public import J2.Triple364Axis.Tone
public import J2.Check.HornerRoot

/-! # Expressing the angular invariant in its quartic parameter -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {p e d t s a b c u v w l x z : K}
open Check.Horner
open FivePairs

def quartic4 : List ℤ := [45,-114,111,-48,8]
def angNum : List ℤ := [1122685515,-2378316573,1763439336,-450714456]

theorem ang_project (h : FivePairs.AngleData p e d t) :
    val p quartic4 = 0 ∧ 4089800*(e^9/(d*t)^2) = val p angNum := by
  have hh : 2*(2-p)*e = 9*(p-1) := by
    apply mul_left_cancel₀ h.en
    linear_combination (p+1)*h.sixth-6*h.seventh
  have hn : 2-p ≠ 0 := by
    intro he
    have hp : p = 2 := by linear_combination -he
    rw [hp] at hh
    norm_num at hh
  have hm : p-1 ≠ 0 := by
    intro hc
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn) h.en (by rw [hh,hc,mul_zero])
  have he : e = 9*(p-1)/(2*(2-p)) := (eq_div_iff (by simpa using hn)).mpr (by rw [mul_comm,hh])
  have hd : d = -9*(p-1)*quad p/(4*(2-p)^2) := by
    have hx : d = (2*e^2+18*e*p-9*e)/18 := by linear_combination h.sixth/18
    rw [hx,he,quad]
    field_simp
    ring
  have ht : t = -3*(p-1)*FivePairs.cubic p/(2-p)^2 := by
    rw [h.fifth,hd,he,quad,FivePairs.cubic]
    field_simp
    ring
  obtain ⟨hb,hc,_⟩ := h.project
  have hd' : d*t = 27*(p-1)^2*(quad p*FivePairs.cubic p)/(4*(2-p)^4) := by
    rw [hd,ht]
    field_simp
    ring
  have hv : 32*(2-p)*(quad p*FivePairs.cubic p)^2*(e^9/(d*t)^2) = 531441*(p-1)^5 := by
    rw [hd',he]
    field_simp [left_ne_zero_of_mul hc,right_ne_zero_of_mul hc]
    norm_num
  refine ⟨?_,?_⟩
  · norm_num [quartic4,val]
    unfold base at hb
    linear_combination hb
  apply mul_left_cancel₀ (show 32*(2-p)*(quad p*FivePairs.cubic p)^2 ≠ 0 by simp [hn,hc])
  rw [mul_left_comm _ (4089800:K),hv]
  unfold base at hb
  simp only [angNum,val,quad,FivePairs.cubic]
  push_cast
  linear_combination -52488*(549568*p^10-6546752*p^9+30612096*p^8-68988608*p^7+
    68468656*p^6+707544*p^5-57653448*p^4+36642633*p^3+5177169*p^2-12335715*p+3384261)*hb

theorem angular.project (h : angular x) : ∃ p, val p quartic4 = 0 ∧ 4089800*x = val p angNum := by
  obtain ⟨p,e,d,t,ha,rfl⟩ := h
  exact ⟨p,ang_project ha⟩

end J2.Triple364Axis
