module

public import J2.TwoFortyFive.Cubic
public import J2.GD.Double35.Pairs

/-! # Even rows of the clock for two pairs of triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial

variable {K : Type*} [Field K] {x y z d e p : K} {f S H M G : Polynomial K}

def clockRow (H M G : Polynomial K) :=
  (4*derivative H*M-2*H*derivative M)*G-5*(H*M)*derivative G

open TwoFortyFive.Triple in
theorem expansion (x y z d e p : K) :
    clockRow (X^4-C x*X^2+C y) (X*(X^2-C z)) (C p*quad e d) =
    C p*(C (5*e)*X^7+C (10*d+8*x-4*z)*X^6+C (3*e*x-9*e*z)*X^5+
      C (-2*d*x-14*d*z-4*x*z-16*y)*X^4+C (e*x*z-11*e*y)*X^3+
      C (6*d*x*z-6*d*y+12*y*z)*X^2+C (7*e*y*z)*X+C (2*d*y*z)) := by
  simp only [clockRow,quad,derivative_mul,map_add,derivative_C,derivative_X,
    derivative_pow,map_sub,map_neg,map_mul,map_ofNat,map_natCast]
  norm_num
  ring

variable [CharZero K]

theorem incompatible (hh : x^3-3*x*y-z*(x^2-2*y) = 0)
    (h₆ : 10*d+8*x-4*z = 0) (h₄ : -(2*d*x)-14*d*z-4*x*z-16*y = 0)
    (h₂ : 6*d*x*z-6*d*y+12*y*z = 0) (hz : z ≠ 0) : False := by
  have hd : d = (2*z-4*x)/5 := by linear_combination h₆/10
  subst d
  have hy : y = (2*x^2+8*x*z-7*z^2)/20 := by linear_combination -h₄/16
  subst y
  apply pow_ne_zero 5 hz
  linear_combination (13*x^2/6-27*x*z/7+283*z^2/168)*h₂ +
    (-52*x^2/35+152*x*z/35-333*z^2/35)*hh

theorem rows (hh : x^3-3*x*y-z*(x^2-2*y) = 0) (hd : G.natDegree = 2)
    (h : clockRow (X^4-C x*X^2+C y) (X*(X^2-C z)) G = 1) : False := by
  obtain ⟨p,e,d,hp,rfl⟩ := TwoFortyFive.Triple.normalize hd
  rw [expansion] at h
  have ht (k : ℕ) := congrArg (fun f : Polynomial K => f.coeff k) h
  have h₀ := congrArg (eval (0:K)) h
  have h₂ := ht 2
  have h₄ := ht 4
  have h₆ := ht 6
  simp only [coeff_C_mul,coeff_add,coeff_C,coeff_X_pow,coeff_X,coeff_one] at h₂ h₄ h₆
  norm_num [hp] at h₂ h₄ h₆
  refine incompatible hh h₆ h₄ h₂ ?_
  rintro rfl
  simp at h₀

variable [IsAlgClosed K]

theorem reduce (h : Clock 3 5 f S 1) (hh : H.Monic) (hm : M.Monic)
    (dh : H.natDegree = 4) (dm : M.natDegree = 3)
    (hf : f = H^3*M) (ho : ∀ w, H.IsRoot w → f.rootMultiplicity w = 3)
    (hl : ∀ w, ¬H.IsRoot w → f.rootMultiplicity w ≤ 1) :
    ∃ G, G.natDegree = 2 ∧ clockRow H M G = 1 := by
  have hm' := hh.mul hm
  have hv : H*M ∣ S := by
    apply NinetyNine.Eight.dvd_orders hm'.ne_zero
    intro w
    have he : f.rootMultiplicity w = 3*H.rootMultiplicity w+M.rootMultiplicity w := by
      rw [hf,rootMultiplicity_mul ((hh.pow 3).mul hm).ne_zero,order_pow hh.ne_zero]
    rw [rootMultiplicity_mul hm'.ne_zero]
    have hu : H.rootMultiplicity w + M.rootMultiplicity w ≤ 1 := by
      by_cases hw : H.IsRoot w
      · have := ho w hw
        have := (rootMultiplicity_pos hh.ne_zero).mpr hw
        omega
      have := hl w hw
      omega
    by_cases hx : 0 < f.rootMultiplicity w
    · have hy := (rootMultiplicity_pos h.nz).mp hx
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hy).1
      omega
    omega
  obtain ⟨G,hg⟩ := hv
  have hs := h.nonzero
  rw [hg] at hs
  have dg : S.natDegree = 4+3+G.natDegree := by
    rw [hg,natDegree_mul hm'.ne_zero (right_ne_zero_of_mul hs),hh.natDegree_mul hm,dh,dm]
  have df : f.natDegree = 15 := by
    rw [hf,(hh.pow _).natDegree_mul hm,natDegree_pow,dh,dm]
  have dd := h.degree (by omega) (by omega)
  refine ⟨G,by omega,?_⟩
  have he := h.eqn
  rw [hf,hg,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [hf,clockRow]
  linear_combination he

end J2.TwoFifty
