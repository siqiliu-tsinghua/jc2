module

public import J2.SevenTen.Transport

/-! # The determinant identities for the first and second variations -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

theorem Effects.det1 (s : Effects f g e b d w H G)
    (h : GD.theta 7 5 f g = C J*X^17) :
    det f g e b = 77*(C J*X^17)*H := by
  rw [s.small,s.large,determinant 11 0,h]
  norm_num [map_ofNat]

theorem Effects.det2 (s : Effects f g e b d w H G)
    (h : GD.theta 7 5 f g = C J*X^17) :
    det f g (2*d) (2*w) = 2*e*b + 70*(C J*X^17)*G := by
  have hz : flow 11 11 229 110 H (det f g e b) = 0 := by
    rw [s.det1 h,flow,show 229 = 119+110 by rfl,axis_mul,
      show axisY 119 (77*(C J*X^17)) = 0 by
        rw [axisY,GD.radial,derivative_mul,derivative_ofNat,derivative_C_mul,
          derivative_X_pow,map_natCast]
        norm_num
        ring]
    ring
  have he : det f g (flow 11 4 159 110 H e) (flow 11 6 179 110 H b) = 2*e*b := by
    have hp := s.small
    have hq := s.large
    simp only [flow,det,axisY,GD.radial,map_sub,derivative_mul,derivative_ofNat] at hz hp hq ⊢
    linear_combination hz + 5*b*hp-7*e*hq
  have ht := determinant 10 1 G f g
  rw [h] at ht
  norm_num [map_ofNat] at ht
  rw [s.small2,s.large2]
  unfold det at he ht ⊢
  linear_combination he+ht

end J2.SevenTen.Grid
