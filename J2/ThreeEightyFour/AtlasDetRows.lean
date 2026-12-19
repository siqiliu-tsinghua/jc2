module

public import J2.ThreeEightyFour.AtlasDetEdges
import J2.Twisted.Raw

/-! # Determine both remaining second rows from the determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

theorem quadratic_solve (ha : a ≠ 0) (hb : b ≠ 0) (hf : f.natDegree ≤ 1)
    (he : f^2-C b*rayPair d*g = C a*(X-C d)) :
    ∃ t : K, t ≠ 0 ∧ f = C t*(X-C d) ∧ -d*t^2 = a ∧ g = C (t^2/b) := by
  rw [rayPair] at he
  have hn : f.eval d = 0 := by
    have hh := congrArg (eval d) he
    simpa using hh
  have hc : X-C d ∣ f := dvd_iff_isRoot.mpr hn
  have hh : f ≠ 0 := by
    intro hz
    have hv := congrArg (eval 0) (show C b*(X*g)+(C a) = 0 from by
      apply mul_left_cancel₀ (X_sub_C_ne_zero d)
      rw [hz] at he
      linear_combination -he)
    simp [ha] at hv
  obtain ⟨t,ht,hv⟩ := Twisted.scalar_of_dvd hh hc (by rw [natDegree_X_sub_C]; exact hf)
  rw [hv] at he
  have ht' : C t^2*(X-C d)-C b*X*g = C a := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero d)
    linear_combination he
  have he' : -d*t^2 = a := by
    have hs := congrArg (eval 0) ht'
    simp only [eval_sub,eval_mul,eval_X,eval_C,eval_pow,mul_zero,zero_mul,sub_zero,zero_sub] at hs
    rw [mul_comm]
    exact hs
  refine ⟨t,ht,hv,he',?_⟩
  rw [← he',map_mul,map_neg,map_pow] at ht'
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hb) X_ne_zero)
  rw [mul_right_comm (C b) X (C _),← map_mul,mul_div_cancel₀ _ hb,map_pow]
  linear_combination -ht'

variable [CharZero K] [IsAlgClosed K]

theorem Bend.rows (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) (ht : (band hor (-2) Y).coeff 2 = 0) :
    ∃ t : K, t ≠ 0 ∧ band hor (-2) Y = C t*(X-C d) ∧
      -d*t^2 = e/3*z^2*(z-v)^2 ∧ band hor (-2) V = C (t^2/(κ^2*z^2)) := by
  have hh := congrArg (band hor (-4)) (u.det h)
  rw [map_sub,band_power (u.y_order h) 2 (by decide),
    band_prod h.f_order (u.v_order h) (by decide),band_shift h.data.d_order 3 (by decide),
    h.d_row,h.f_row u.head] at hh
  exact quadratic_solve
    (mul_ne_zero (mul_ne_zero (div_ne_zero h.data.en (by norm_num)) (pow_ne_zero _ h.data.raw.zn))
      (pow_ne_zero _ (sub_ne_zero.mpr h.data.raw.diff)))
    (mul_ne_zero (pow_ne_zero _ u.head.kn) (pow_ne_zero _ h.data.raw.zn))
    (degree_drop (quadratic_bound _) ht) hh

end J2.ThreeEightyFour.Atlas
