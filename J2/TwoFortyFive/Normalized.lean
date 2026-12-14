module

public import J2.TwoFortyFive.Amplitudes
public import J2.TwoFortyFive.Cubic

/-! # Attaching the three normalized positions to the fifth-power obstruction -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive.Triple
open Polynomial GD.Double35

variable {K : Type*} [Field K] {f G : Polynomial K} {x y z J v w u t r : K}

theorem as_cubic (x y z : K) :
    triple x y z = GD.Triples.cubic (-(x+y+z)) (x*y+y*z+z*x) (-(x*y*z)) := by
  simp only [triple,GD.Triples.cubic,map_neg,map_add,map_mul]
  ring

theorem node_of_factor (ht : t ≠ 0)
    (he : triple (t*x) (t*y) (t*z) =
      GD.Triples.cubic (7*t) (r*t^2) ((2*r-21)*t^3)) : node r x = 0 := by
  have hv := congrArg (eval (t*x)) he
  simp only [triple,GD.Triples.cubic,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,
    sub_self,zero_mul] at hv
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  unfold node
  linear_combination -hv

theorem incompatible [CharZero K] (h : f = triple x y z^2*X) (hj : J ≠ 0)
    (hd : G.natDegree = 2) (hg : reducedClock (triple x y z) X G = 1)
    (hv : Law J (amplitude f 2 x) v) (hw : Law J (amplitude f 2 y) w)
    (hu : Law J (amplitude f 2 z) u) (hs : v+w+u = 0) : False := by
  rw [as_cubic] at hg
  obtain ⟨t,r,ht,hr,ha,hb,hc⟩ := shapes hd hg
  have he := as_cubic x y z
  rw [ha,hb,hc] at he
  obtain ⟨x,rfl⟩ : t ∣ x := (isUnit_iff_ne_zero.mpr ht).dvd
  obtain ⟨y,rfl⟩ : t ∣ y := (isUnit_iff_ne_zero.mpr ht).dvd
  obtain ⟨z,rfl⟩ : t ∣ z := (isUnit_iff_ne_zero.mpr ht).dvd
  have h₀ : x+y+z+7 = 0 := by
    apply mul_left_cancel₀ ht
    linear_combination -ha
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := cancel h hj hv hw hu hs
  have hx := node_of_factor ht he
  rw [rotate] at he
  have hy := node_of_factor ht he
  rw [rotate] at he
  have hz := node_of_factor ht he
  exact Witness.impossible ⟨hr,h₀,hx,hy,hz,h₁,h₂,h₃,h₄⟩

end J2.TwoFortyFive.Triple
