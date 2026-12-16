module

public import J2.TwoQuintics.Mother
public import J2.Check.Bezout3

/-! # A cubic angle constraint incompatible with the sextic position equation -/

@[expose] public section
noncomputable section
namespace J2.TwoQuintics
open Check.Bezout3

variable {K : Type*} [Field K] [CharZero K] {x y z t u : K}

def angle (x : K) := 9*x^3-234*x^2+117*x-44

def comparison (t : K) :=
  1936*t^6 + 128040*t^5 + 6480429*t^4 - 4232806*t^3 +
    6480429*t^2 + 128040*t + 1936

theorem compare_angles (h : angle y = 0) (k : angle (-t*y) = 0) :
    (t+1)^3*comparison t = 0 := by
  have h₁ : eval ⟨-44,117,-234,9⟩ y = 0 := by
    unfold angle at h
    unfold eval
    linear_combination h
  have h₂ : eval ⟨-44,-117*t,-234*t^2,-9*t^3⟩ y = 0 := by
    unfold angle at k
    unfold eval
    linear_combination k
  have hv := bezout_zero h₁ h₂
  unfold bezout det at hv
  unfold comparison
  linear_combination hv/32076

def symmetric (v : K) := 1936*v^3+128040*v^2+6474621*v-4488886

theorem coprime (h : u^3-21*u^2+270*u-1916 = 0)
    (k : (u^3-3*u+2)*symmetric (u^3-3*u) = 0) : False := by
  have h₁ : eval ⟨-1916,270,-21,1⟩ u = 0 := by
    unfold eval
    linear_combination h
  have h₂ : eval ⟨-12052413340,1506951489,20407605,0⟩ u = 0 := by
    unfold symmetric at k
    unfold eval
    linear_combination (k - (1936*u^9 + 40656*u^8 + 307824*u^7 - 671528*u^6 -
      19213128*u^5 + 366440448*u^4 + 11602667933*u^3 + 107908314009*u^2 -
      164586076743*u - 10360835735673)*h)/1647086
  have hx := bezout_zero h₁ h₂
  norm_num [bezout,det] at hx

/-- Put u = z + 1/z. Then the reciprocal sextic reduces to a cubic and
    the comparison of two independent angular parameters reduces to a quadratic. -/
theorem incompatible (h : position z = 0) (h₁ : angle x = 0)
    (h₂ : angle y = 0) (he : x = -(z^3)*y) : False := by
  have hz : z ≠ 0 := by intro hn; simp [position,hn] at h
  let u := z+z⁻¹
  let t := z^3
  have ht : t ≠ 0 := pow_ne_zero _ hz
  apply coprime (u := u)
  · have hx : z^3*(u^3-21*u^2+270*u-1916) = position z := by
      unfold u position
      field_simp
      ring
    exact (mul_eq_zero.mp (hx.trans h)).resolve_left ht
  have hu : u^3-3*u = t+t⁻¹ := by
    unfold t u
    field_simp
    ring
  rw [hu]
  have hs : t^3*symmetric (t+t⁻¹) = comparison t := by
    unfold comparison symmetric
    field_simp
    ring
  have hp : (t+1)^3*comparison t = 0 := compare_angles h₂ (he ▸ h₁)
  rcases mul_eq_zero.mp hp with hh | hh
  · have : t = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hh)
    rw [this]
    norm_num
  rw [(mul_eq_zero.mp (hs.trans hh)).resolve_left (pow_ne_zero _ ht),mul_zero]

end J2.TwoQuintics
