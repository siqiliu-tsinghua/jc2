module

public import J2.ThreeEightyFour.QuinticRatios

/-! # Reduction of the leading root equations to weights four, five and six -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]

def quartic (a b X w : K) : K :=
  75*X^4 + 300*X^3*a - 150*X^2*a^2*w^2 + 300*X^2*a^2 - 60*X^2*b*w^2 + 600*X^2*b -
  300*X*a^3*w^2 - 120*X*a*b*w^2 + 1200*X*a*b + 75*a^4*w^4 - 300*a^4*w^2 + 60*a^2*b*w^4 -
  840*a^2*b*w^2 - 1200*a^2*b*w + 12*b^2*w^4 - 260*b^2*w^2 - 600*b^2*w - 600*b^2

/-- Four weighted homogeneous constraints, with the quartic nonzero. -/
structure HomogeneousRows (a b X w : K) : Prop where
  ne : quartic a b X w ≠ 0
  ratio : 400*b^2 = w * quartic a b X w
  eq4 : (X+a)*(5*X^3 - 5*X*a^2*w^2 - 2*b*w^2*(X+a)) = 0
  eq5 :
    25*X^5 + 55*X^4*a - 50*X^3*a^2*w^2 + 60*X^3*a^2 - 20*X^3*b*w^2 + 120*X^3*b -
    70*X^2*a^3*w^2 + 20*X^2*a^3 - 32*X^2*a*b*w^2 + 240*X^2*a*b + 25*X*a^4*w^4 -
    60*X*a^4*w^2 + 20*X*a^2*b*w^4 - 160*X*a^2*b*w^2 - 160*X*a^2*b*w + 80*X*a^2*b +
    4*X*b^2*w^4 - 52*X*b^2*w^2 - 80*X*b^2*w - 40*X*b^2 + 15*a^5*w^4 - 20*a^5*w^2 +
    16*a^3*b*w^4 - 96*a^3*b*w^2 - 80*a^3*b*w + 4*a*b^2*w^4 - 52*a*b^2*w^2 - 80*a*b^2*w -
    40*a*b^2 = 0
  eq6 :
    375*X^6 + 1000*X^5*a - 1125*X^4*a^2*w^2 + 1000*X^4*a^2 - 450*X^4*b*w^2 + 2750*X^4*b -
    2000*X^3*a^3*w^2 - 800*X^3*a*b*w^2 + 5000*X^3*a*b + 1125*X^2*a^4*w^4 - 2000*X^2*a^4*w^2 +
    900*X^2*a^2*b*w^4 - 6700*X^2*a^2*b*w^2 - 4000*X^2*a^2*b*w + 1000*X^2*a^2*b +
    180*X^2*b^2*w^4 - 2300*X^2*b^2*w^2 - 2000*X^2*b^2*w + 1000*X^2*b^2 + 1000*X*a^5*w^4 +
    800*X*a^3*b*w^4 - 5000*X*a^3*b*w^2 + 160*X*a*b^2*w^4 - 2000*X*a*b^2*w^2 + 4000*X*a*b^2 -
    375*a^6*w^6 + 1000*a^6*w^4 - 450*a^4*b*w^6 + 3950*a^4*b*w^4 + 4000*a^4*b*w^3 -
    1000*a^4*b*w^2 - 180*a^2*b^2*w^6 + 2620*a^2*b^2*w^4 + 3600*a^2*b^2*w^3 - 1800*a^2*b^2*w^2 -
    4000*a^2*b^2*w - 24*b^3*w^6 + 480*b^3*w^4 + 800*b^3*w^3 - 600*b^3*w^2 - 2400*b^3*w -
    2000*b^3 = 0

variable {a b c X w E H : K}

set_option maxHeartbeats 5000000 in
theorem Ratios.homogeneous (s : Ratios a b c X w E H) :
    HomogeneousRows a b X w := by
  have he : E = (-5*X^2 + 20*X + 5*a^2*w^2 + 40*a + 2*b*w^2 - 20*b - 10)/10 := by
    linear_combination s.eq16/10
  have hh : H =
      (-5*X^3 + 10*X^2*a - 15*X^2 + 5*X*a^2*w^2 - 60*X*a + 2*X*b*w^2 + 20*X*b +
      40*X - 10*a^3*w^2 + 15*a^2*w^2 - 90*a^2 - 2*a*b*w^2 + 60*a*b + 80*a + 6*b*w^2 -
      60*b - 10)/10 := by
    have hj := s.eq17
    rw [he] at hj
    linear_combination hj/5
  have hc : c = quartic a b X w / 400 := by
    have hj := s.eq18
    rw [he,hh] at hj
    unfold quartic
    linear_combination -hj/20
  have hu := s.eq19
  have hv := s.eq20
  have hr := s.eq21
  simp only [he,hh,hc,quartic] at hu hv hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hx
    apply s.ne
    rw [hc,hx,zero_div]
  · linear_combination 400*s.ratio + 400*w*hc
  · linear_combination 10*hu
  · linear_combination 40*(hu+hv)
  · linear_combination 400*hr + 2000*hv + 2000*a*hu

end J2.ThreeEightyFour.Quintic
