module

public import J2.Sixteen380.Obstruction

/-! # Specialization of the normalized reciprocal roots and their weighted sum -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

namespace Orbit
open Good IsLocalRing
variable {K : Type*} [Field K] {A : ValuationSubring K}
    {r s t d e f k l m y z : K}

theorem integral (hr : r^3+r^2+y*r+z = 0) (hy : Red A y 86) (hz : Red A z 53) :
    ∃ i, Red A r i := by
  apply Red.exists_of_mem
  by_contra hn
  have h : r ≠ 0 := fun he => hn (he.symm ▸ A.zero_mem)
  have he : 1+r⁻¹+y*(r⁻¹)^2+z*(r⁻¹)^3 = 0 := by
    field_simp
    linear_combination hr
  have hu := Red.reciprocal hn
  have hi := ((((Red.one A).add hu).add (hy.mul (hu.pow 2))).add (hz.mul (hu.pow 3))).of_eq_zero he
  simp at hi

theorem of_sums (hs : r+s+t = -1) (hp : r*s+r*t+s*t = y) (ht : r*s*t = -z) :
    r^3+r^2+y*r+z = 0 := by
  linear_combination r^2*hs - r*hp + ht

theorem impossible [CharZero K] (ha : ninth 1 y z = 0) (hb : tenth 1 y z = 0)
    (hs : r+s+t = -1) (hp : r*s+r*t+s*t = y) (ht : r*s*t = -z)
    (hk : Angle k) (hl : Angle l) (hm : Angle m)
    (hd : d^11*k*((r-s)*(r-t))^13 = r^20)
    (he : e^11*l*((s-t)*(s-r))^13 = s^20)
    (hf : f^11*m*((t-r)*(t-s))^13 = t^20) (hu : d+e+f = 0) : False := by
  obtain ⟨A,hA,hy,hz⟩ := place ha hb
  obtain ⟨i,hi⟩ := integral (of_sums hs hp ht) hy hz
  obtain ⟨j,hj⟩ := integral (of_sums (r := s) (s := t) (t := r)
    (by linear_combination hs) (by linear_combination hp) (by linear_combination ht)) hy hz
  obtain ⟨l,hl'⟩ := integral (of_sums (r := t) (s := r) (t := s)
    (by linear_combination hs) (by linear_combination hp) (by linear_combination ht)) hy hz
  have h : Triple i j l := by
    constructor
    · exact ((hi.add hj).add hl').unique (hs.symm ▸ (Red.one _).neg)
    · exact (((hi.mul hj).add (hi.mul hl')).add (hj.mul hl')).unique (hp.symm ▸ hy)
    · exact ((hi.mul hj).mul hl').unique (ht.symm ▸ hz.neg)
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := reduce_weight h hi hj hl' hk hd
  obtain ⟨v,hv₁,hv₂,_⟩ := reduce_weight h.rotate hj hl' hi hl he
  obtain ⟨w,hw₁,hw₂,_⟩ := reduce_weight h.rotate.rotate hl' hi hj hm hf
  exact h.independent hu₂ hv₂ hw₂ hu₃ (((hu₁.add hv₁).add hw₁).of_eq_zero hu)

end Orbit

end J2.Sixteen380
