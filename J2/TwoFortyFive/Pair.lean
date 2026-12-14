module

public import J2.TwoFortyFive.Ratio
public import J2.TwoFortyFive.Collect

/-! # Excluding two double roots with the third swapped moment alone -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial Residue GD.Double35

variable {K : Type*} [Field K] [CharZero K] {a b J u v w r t : K}

theorem forbidden (ha : a^2-3*a+1029 = 0) (hb : b^2-3*b+1029 = 0)
    (he : a*t+b = 0) : (t+1)*(343*(t-1)^2+3*t) = 0 := by
  have h₁ : (t+1)*(a*t-343*(t-1)) = 0 := by
    linear_combination (hb+(a*t-b+3)*he-t^2*ha)/3
  rcases mul_eq_zero.mp h₁ with h|h
  · rw [h,zero_mul]
  apply mul_eq_zero.mpr
  right
  linear_combination (t^2*ha-(a*t+343*(t-1)-3*t)*h)/343

theorem bezout (h : quartic r = 0)
    (hg : (r^4+1)*(343*(r^4-1)^2+3*r^4) = 0) : False := by
  unfold quartic at h
  have he : (21368131740:K) = 0 := by
    linear_combination (2403854789*r^11-3074324778*r^10+1937374789*r^9-1101187780*r^8-
      1779054809*r^7+2734018018*r^6-1787250809*r^5+1091556400*r^4-3114503011*r^3+
      3671529622*r^2-2656219011*r+2192744180)*h +
      (-7008323*r^3-61120184*r^2-56184323*r+55904920)*hg
  norm_num at he

theorem incompatible (h₁ : Law J u v) (h₂ : Law J (-r*u) w)
    (hj : J ≠ 0) (hv : v+w = 0) (hr : quartic r = 0) : False := by
  obtain ⟨x,hx,he⟩ := h₁
  obtain ⟨y,hy,hf⟩ := h₂
  rw [show w = -v by linear_combination hv] at hf
  apply bezout hr
  apply forbidden hx hy
  apply mul_left_cancel₀ (pow_ne_zero 3 hj)
  linear_combination -(r^4*he+hf)/1024

variable [IsAlgClosed K] {f M S : Polynomial K} {P Q R : Plane K}

theorem two (h : Input P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (ha : f.rootMultiplicity a = 2) (hb : f.rootMultiplicity b = 2) (hn : a ≠ b)
    (hl : ∀ z, z ∉ [a,b] → f.rootMultiplicity z ≤ 1) : False := by
  have h₀ : 0 ≠ a := by rintro rfl; omega
  have h₁ : 0 ≠ b := by rintro rfl; omega
  obtain ⟨w,hw,hu⟩ := collect h hz (xs := [a,b]) (by simp [h₀,h₁,hn]) (by simp [ha,hb]) hl
  let H := (X-C a)*(X-C b)
  have hm : H.Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
  have dh : H.natDegree = 2 := by
    rw [show H = _ from rfl,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hv : H^2 ∣ f := by
    have hc := coprime_linear (z := a) (v := X-C b) (by simp [sub_ne_zero.mpr hn])
    rw [show H = _ from rfl,mul_pow]
    exact hc.pow.mul_dvd ((le_rootMultiplicity_iff h.monic.ne_zero).mp ha.ge)
      ((le_rootMultiplicity_iff h.monic.ne_zero).mp hb.ge)
  obtain ⟨M,hf⟩ := hv
  have hm' := (hm.pow 2).of_mul_monic_left (show (_*M).Monic by rw [← hf]; exact h.monic)
  have dm := h.degree
  rw [hf,(hm.pow 2).natDegree_mul hm',natDegree_pow,dh] at dm
  have ho (z : K) : f.rootMultiplicity z ≤ 2 := by
    by_cases ht : z ∈ [a,b]
    · simp at ht; rcases ht with rfl|rfl <;> omega
    have := hl z ht
    omega
  have hs (z : K) : M.rootMultiplicity z ≤ 1 := by
    have he := ho z
    rw [hf,rootMultiplicity_mul ((hm.pow 2).mul hm').ne_zero,order_pow hm.ne_zero] at he
    by_cases ht : z ∈ [a,b]
    · have hr : 0 < H.rootMultiplicity z := by
        apply (rootMultiplicity_pos hm.ne_zero).mpr
        simp at ht
        rcases ht with rfl|rfl <;> simp [H,IsRoot]
      omega
    have hy := hl z ht
    rw [hf,rootMultiplicity_mul ((hm.pow 2).mul hm').ne_zero,order_pow hm.ne_zero] at hy
    omega
  obtain ⟨S,hs'⟩ := h.clock
  obtain ⟨G,dg,hg⟩ := reduce hs' hm hm' dh (by omega) (n := 1) rfl hf ho hs
  obtain ⟨r,hz',hr⟩ := pair_ratio (by omega : M.natDegree = 3) dg hg
  have h₂ : f = (X-C a)^2*((X-C b)^2*M) := by rw [hf,show H = _ from rfl,mul_pow,mul_assoc]
  have h₃ : f = (X-C b)^2*((X-C a)^2*M) := by rw [h₂,mul_left_comm]
  have ht : amplitude f 2 b = -r*amplitude f 2 a := by
    rw [amplitude_factor h₂,amplitude_factor h₃,eval_mul,eval_mul,eval_pow,eval_pow,
      eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C]
    linear_combination -(a-b)^2*hz'
  have hb' := hu b (by simp)
  rw [ht] at hb'
  exact incompatible (hu a (by simp)) hb' h.jn (by simpa using hw) hr

end J2.TwoFortyFive
