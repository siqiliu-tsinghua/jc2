module

public import J2.Five357.Homogeneous
public import J2.Residue.Lead

/-! # Divisibility at the regular light point -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {E : ℕ} {β a b δ μ η ν : K}

def turn (μ η ν : K) := C ν + C μ*x K + C η*x K^2 + x K^3*y K
def change (μ η ν : K) := subst (x K) (turn μ η ν)

theorem turn_x (μ η ν : K) : change μ η ν (x K) = x K := subst_x _ _
theorem turn_y (μ η ν : K) : change μ η ν (y K) = turn μ η ν := subst_y _ _
theorem turn_C (μ η ν t : K) : change μ η ν (C t) = C t := subst_C _ _ _

theorem quad_unit (δ μ η : K) (hν : ν ≠ 0) :
    border (change μ η ν (quad δ)) ≠ 0 := by
  simp [change,quad,turn,hν]

def offset (δ β a b : K) := -β*(a*(δ-a)+β*b)

/-- The three lowest coefficients of the light parameter vanish if the centre,
tangent and quadratic coefficient are chosen from the original light arc. -/
theorem projected_order (δ a b : K) (hβ : β ≠ 0) :
    x K^3 ∣ change (δ-a) (offset δ β a b) (-β⁻¹) (projected δ β a b) := by
  let μ := δ-a
  let η := offset δ β a b
  let M := turn μ η (-β⁻¹)
  let D := M*(M-C δ*x K)
  let T := C η+x K*y K
  let W := C β*D*(M*T-C a*(C μ+x K*T))-C b
  have hw : x K ∣ W := by
    apply x_dvd
    simp only [W,D,M,T,turn,map_sub,map_add,map_mul,map_pow,border_x,border_y,border_C,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,
      add_zero,sub_zero]
    simp only [← map_mul,← map_sub]
    rw [show β*(-β⁻¹ * -β⁻¹)*(-β⁻¹*η-a*μ)-b = 0 by
      unfold η μ offset; field_simp; ring,map_zero]
  have hu : (C β : Plane K)*C (-β⁻¹) = -1 := by
    rw [← map_mul,mul_neg,mul_inv_cancel₀ hβ,map_neg,map_one]
  have he : M + C β*D - C a*x K = x K^2*C β*(M*T-C a*(C μ+x K*T)) := by
    unfold D M T turn μ
    rw [map_sub]
    linear_combination (C (-β⁻¹) + (C δ-C a)*x K + C η*x K^2 + x K^3*y K - C a*x K)*hu
  have hh : change μ η (-β⁻¹) (projected δ β a b) = x K^2*W := by
    simp only [projected,quad,map_add,map_mul,map_pow,map_sub,turn_x,turn_y,turn_C]
    change M*D + C β*D^2 - C a*x K*D - C b*x K^2 = x K^2*W
    unfold W
    linear_combination D*he
  change x K^3 ∣ change μ η (-β⁻¹) _
  rw [hh,pow_succ]
  exact mul_dvd_mul_left _ hw

theorem Pull.regular (h : Pull E δ P A) (hp : Bound (dir 1 1) P (↑(2*E:ℕ)))
    (hl : Light E P β a b) (hν : ν ≠ 0)
    (ht : x K^3 ∣ change μ η ν (projected δ β a b)) :
    x K^E ∣ change μ η ν A := by
  apply x_pow_cancel (P := change μ η ν (quad δ)^(3*E))
    (by rw [map_pow]; exact pow_ne_zero _ (quad_unit δ μ η hν))
  rw [← map_pow,← map_mul,h.light hp β a b,map_sum]
  apply Finset.dvd_sum
  intro m hm
  have hi := hl m hm
  rw [wt_inward] at hi
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,turn_x]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (x K) (show E ≤ m 0+3*m 1 by omega)).trans
  rw [pow_add,pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ht _)

end J2.Five357
