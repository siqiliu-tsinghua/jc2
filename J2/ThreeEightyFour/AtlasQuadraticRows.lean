module

public import J2.ThreeEightyFour.AtlasAxialExact
import J2.Twisted.Raw

/-! # Matching the quadratic horizontal rows with their two extreme coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


def rayPair (d : K) := X*(X-C d)

theorem ray_pair_ne (d : K) : rayPair d ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

theorem ray_pair_coeff (d : K) : (rayPair d).coeff 2 = 1 := by
  rw [rayPair,show (2:ℕ) = 1+1 by decide,coeff_X_mul]
  simp

theorem shape_two (hd : d ≠ 0) (hf : f.natDegree ≤ 2) (h₀ : f.eval 0 = 0)
    (h₁ : f.eval d = 0) : f = C (f.coeff 2)*rayPair d := by
  by_cases hn : f = 0
  · simp [hn]
  obtain ⟨t,_,ht⟩ := two_zeros (neg_ne_zero.mpr hd) hn hf h₀ (by rwa [neg_neg])
  rw [basePair,map_neg,← sub_eq_add_neg,← rayPair] at ht
  rw [ht,coeff_C_mul,ray_pair_coeff,mul_one]

theorem quadratic_bound (P : Plane K) : (band hor (-2) P).natDegree ≤ 2 := by
  apply band_le
  intro m _ hm
  rw [wt_inward] at hm
  omega

theorem Reduced.m_row [IsAlgClosed K] (h : Reduced P Q S I M D N F z v d e) :
    band hor (-2) M = C (z^2*(z-v)^2)*rayPair d := by
  obtain ⟨t,ht,hm⟩ := h.data.m_lead
  rw [mul_assoc,← rayPair] at hm
  have he := band_border M 2
  change (band hor (-2) M).coeff 2 = _ at he
  rw [hm,coeff_C_mul,ray_pair_coeff,mul_one,h.m_head,baseTriple,basePair,
    mul_pow,mul_pow,mul_assoc,coeff_X_pow_mul'] at he
  simp [coeff_zero_eq_eval_zero] at he
  rw [hm,he]

structure Crown (N F : Plane K) (z v k : K) : Prop where
  kn : k ≠ 0
  quartic : border F = (C k*basePair z)^2
  quintic : border N = baseTriple z v*(C k*basePair z)

variable [CharZero K] [IsAlgClosed K]

theorem Reduced.quadratic (h : Reduced P Q S I M D N F z v d e) :
    band hor (-2) N ^ 2 = band hor (-2) F * band hor (-2) M := by
  have hh := congrArg (band hor (-4)) h.det
  rw [map_sub,band_lower (((bound_x K hor).pow 5).mul h.data.d_order) (by decide),
    band_power h.n_order 2 (by decide),band_prod h.f_order h.data.m_order (by decide)] at hh
  exact sub_eq_zero.mp hh

theorem Reduced.n_row {k : K} (h : Reduced P Q S I M D N F z v d e) (hk : Crown N F z v k) :
    band hor (-2) N = C (k*z^2*(z-v))*rayPair d := by
  have hh := h.quadratic
  rw [h.m_row] at hh
  have hl (c : K) (hc : (rayPair d).eval c = 0) :
      (band hor (-2) N).eval c = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [← eval_pow,hh,eval_mul,eval_mul,hc,mul_zero,mul_zero]
  have hg := shape_two h.data.raw.dn (quadratic_bound N)
    (hl 0 (by simp [rayPair])) (hl d (by simp [rayPair]))
  have he := band_border N 2
  change (band hor (-2) N).coeff 2 = _ at he
  rw [hk.quintic,show baseTriple z v*(C k*basePair z) =
    X^2*(C k*(X+C z)^2*(X+C (z-v))) by unfold baseTriple basePair; ring,
    coeff_X_pow_mul'] at he
  simp [coeff_zero_eq_eval_zero] at he
  exact hg.trans (by rw [he])

theorem Reduced.f_row {k : K} (h : Reduced P Q S I M D N F z v d e) (hk : Crown N F z v k) :
    band hor (-2) F = C (k^2*z^2)*rayPair d := by
  have hn : band hor (-2) M ≠ 0 := by
    rw [h.m_row]
    exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h.data.raw.zn)
      (pow_ne_zero _ (sub_ne_zero.mpr h.data.raw.diff)))) (ray_pair_ne _)
  apply mul_right_cancel₀ hn
  rw [← h.quadratic,h.n_row hk,h.m_row]
  simp only [map_mul,map_pow]
  ring

end J2.ThreeEightyFour.Atlas
