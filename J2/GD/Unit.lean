module

public import J2.Residue.Weight

/-! # A local Jacobian with a polynomial unit at the chosen point -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.GD
open Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {a b k E F n : ℕ}

theorem unit_zoom (hp : Bound (inward a b) P (-((a:ℤ)*k))) (hl : a*k ≤ b*E)
    (he : a*k ≤ a+b*n) (hj : localJac E F P Q = x K^n*W) :
    localJac (↑(b*E-a*k:ℕ)) (↑(b*F:ℕ))
      (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q) =
        x K^(a+b*n-a*k)*(C (b:K)*zoom a b W) := by
  have ht := reindex_inward hp (nonpos Q a b) E F
  rw [add_zero,add_zero,← sub_eq_add_neg,hj,← mul_assoc] at ht
  rw [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,zoom_zero,ht]
  have hh : (b:Plane K)*x K^n = monomial (idx n 0) (b:K) := by
    rw [monomial_pair,idx_left,idx_right,pow_zero,mul_one,map_natCast]
  have hx := ((bound_x K (inward a b)).pow n).C_mul (b:K)
  rw [map_natCast,inward_zero,mul_neg] at hx
  have hg := hx.mono (show -((n:ℤ)*b) ≤ -((a:ℤ)*k)+a by
    have h' : (a:ℤ)*k ≤ a+b*n := by exact_mod_cast he
    rw [mul_comm]; omega)
  rw [Int.cast_natCast,show -((a:ℤ)*k)+a = (-((a:ℤ)*k)+a)+0 by ring,
    hg.reindex_mul (nonpos W a b),← zoom_zero,hh,reindex_term,
    wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero,add_zero,pow_zero,mul_one]
  rw [show (-((a:ℤ)*k)+a-( -(b*(n:ℤ)))).toNat = a+b*n-a*k by
    rw [← Nat.cast_mul,← Nat.cast_mul]; omega]
  ring

theorem center_dvd (h : x K^n ∣ localJac E F P Q) (z : K) :
    x K^n ∣ localJac E F (center z P) (center z Q) := by
  have ht := map_dvd (center z) h
  rw [center,localJac_subst_y]
  simpa [center,y] using ht

theorem unit_layer (ha : 0 < a) (hb : 0 < b) (hw : (border W).eval 0 ≠ 0)
    (hj : localJac E F P Q = x K^n*W) :
    Layer a b (↑E+↑F) (localJac E F P Q) (b*((E:ℤ)+F-n))
      (Polynomial.C ((border W).eval 0)) := by
  have hh := nonpos W a b
  have hl : Layer a b 0 W 0 (Polynomial.C ((border W).eval 0)) := by
    rw [← zoom_border ha hb,zoom_zero,hh.border_reindex]
    refine ⟨?_,by simp⟩
    rw [mul_zero,sub_zero]
    exact top_of_mem hh (m := idx 0 0)
      (by rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff] at hw
          exact mem_support_iff.mpr hw) (by simp [wt_inward])
  have hx := (layer_x_pow (K := K) a b n).mul hl
  rw [add_zero,add_zero,one_mul] at hx
  rw [hj]
  constructor <;> rw [show (b:ℤ)*((E:ℤ)+F-n)-b*(E+F) = 0-b*(n:ℤ) by ring]
  · exact hx.top
  · exact hx.row

end J2.GD
