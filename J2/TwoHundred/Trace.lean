module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # A characteristic-zero certificate against cancellation of three cubic roots

The normalized inverse of the fourth power of the derivative reduces to a
quadratic. Its trace and norm violate the identity for three cubes whose
cube roots sum to zero. -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Cubic

variable {K : Type*} [Field K] {x y z a b c t : K}

def p (x : K) := x^3+8*x^2+40*x+48
def q (x : K) := 15*x^2+96*x+448
def denom (x : K) := x^2*(3*x^2+16*x+40)^4

theorem inverse (hx : p x = 0) : q x*denom x = 202309632 := by
  unfold p at hx
  unfold q denom
  linear_combination (1215*x^9 + 23976*x^8 + 233928*x^7 + 1401264*x^6 + 5573184*x^5 +
    14750976*x^4 + 24794368*x^3 + 21668864*x^2 + 3512320*x - 4214784)*hx

theorem difference (hx : p x = 0) (hy : p y = 0) (hxy : x ≠ y) :
    x^2+x*y+y^2+8*(x+y)+40 = 0 := by
  unfold p at hx hy
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  linear_combination hx-hy

theorem values (hx : p x = 0) (hy : p y = 0) (hz : p z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    q x+q y+q z = 336 ∧ q x*q y*q z = 1792 := by
  have h₁ := difference hx hy hxy
  have h₂ := difference hx hz hxz
  have hs : x+y+z = -8 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination h₁-h₂
  have hp : x*y+x*z+y*z = 40 := by linear_combination (x+y)*hs-h₁
  have ht : x*y*z = -48 := by
    unfold p at hx
    linear_combination hx-x^2*hs+x*hp
  constructor
  · unfold q
    linear_combination (15*(x+y+z-8)+96)*hs-30*hp
  · let S := x+y+z
    let P := x*y+x*z+y*z
    let T := x*y*z
    calc
      _ = 15^3*T^2 + 15^2*96*P*T + 15^2*448*(P^2-2*S*T) + 15*96^2*S*T +
          15*96*448*(S*P-3*T) + 15*448^2*(S^2-2*P) + 96^3*T +
          96^2*448*P + 96*448^2*S + 448^3 := by unfold q S P T; ring
      _ = 1792 := by unfold S P T; rw [hs,hp,ht]; ring

theorem no_sum [CharZero K] (hx : p x = 0) (hy : p y = 0) (hz : p z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ht : t ≠ 0)
    (ha : a^3 = t*q x) (hb : b^3 = t*q y) (hc : c^3 = t*q z)
    (he : a+b+c = 0) : False := by
  obtain ⟨hs,hp⟩ := values hx hy hz hxy hxz hyz
  have h : a^3+b^3+c^3 = 3*a*b*c := by
    linear_combination (a^2+b^2+c^2-a*b-b*c-c*a)*he
  have h' : (t*(q x+q y+q z))^3 = 27*t^3*(q x*q y*q z) := by
    calc
      _ = (a^3+b^3+c^3)^3 := by rw [ha,hb,hc]; ring
      _ = _ := by rw [h,mul_pow,mul_pow,mul_pow,ha,hb,hc]; ring
  rw [hs,hp,mul_pow,mul_comm (27:K),mul_assoc] at h'
  exact absurd (mul_left_cancel₀ (pow_ne_zero 3 ht) h') (by norm_num)

end J2.TwoHundred.Cubic
