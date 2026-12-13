module

public import J2.TwoSeven.Relations

/-! # The quintic parameter of the sevenfold corner -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven

variable {K : Type*} [Field K] [CharZero K] {k b c z E G : K}

def quintic (z : K) :=
  169*z^5-5044*z^4+3472*z^3-39600*z^2+59904*z-110592

def numerator (z : K) :=
  -29575*z^4+779948*z^3+2400912*z^2+7159248*z-34145280

theorem Relations.cubics (h : Relations k b c z E G) :
    -32*k^3-384*k^2+6*k*z^2-96*k*z-1440*k+z^3-576*z-1728 = 0 ∧
    -16*k^2*z+48*k^2-8*k*z^2-144*k*z+288*k-z^3-288*z+432 = 0 := by
  have he : E = (8*k-z)/12 := by linear_combination h.fifth/12
  have hg : G = -4*E+2*k-1 := by linear_combination h.fourth
  have hc : c = k-2*E-2*G := by linear_combination h.constant
  have hb : b = (E-k)^2+2*G-z/3 := by linear_combination h.linear/3
  have h₂ := h.second
  have h₃ := h.third
  rw [hc,hb,hg,he] at h₂ h₃
  constructor
  · linear_combination 288*h₂
  · linear_combination 144*h₃

theorem Relations.eliminate (h : Relations k b c z E G) (hz : z ≠ 0) :
    quintic z = 0 ∧ 8043264*k = numerator z := by
  obtain ⟨ha,hb⟩ := h.cubics
  constructor
  · unfold quintic
    apply mul_left_cancel₀ (show 9*z ≠ 0 from mul_ne_zero (by norm_num) hz)
    linear_combination
      (104*k*z^3-592*k*z^2+1608*k*z-2304*k+52*z^4+400*z^3-1092*z^2+3312*z-3456)*ha +
      (-208*k^2*z^2+560*k^2*z-1536*k^2-1704*k*z^2+3264*k*z-11520*k+
        52*z^4-1121*z^3-624*z^2-2880*z-13824)*hb
  · unfold numerator
    apply mul_left_cancel₀ (show 9*z ≠ 0 from mul_ne_zero (by norm_num) hz)
    linear_combination
      (18200*k*z^2-40368*k*z-42696*k+9100*z^3+101616*z^2+70020*z-441072)*ha +
      (-36400*k^2*z-28464*k^2-298200*k*z-464832*k+9100*z^3-164559*z^2-
        772848*z-1764288)*hb

end J2.TwoSeven
