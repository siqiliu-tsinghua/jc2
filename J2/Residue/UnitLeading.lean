module

public import J2.Poles.SingleMoment
public import J2.Cover.Grid

/-! # Removing a nonvanishing weight at the leading residue index -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q G : Plane K} {a b m n i N p : ℕ} {z : K}

theorem initial_unit (G : Plane K) (ha : 0 < a) (hb : 0 < b) :
    initialCol (center z G) a b 0 = C ((border G).eval z) := by
  rw [initialCol,Nat.cast_zero,mul_zero,neg_zero,← zoom_zero,zoom_border ha hb,
    border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]

/-- A weight nonzero at the center can be divided out at a terminal
leading index, retaining the degree and missing coefficient. -/
theorem Vanishes.unit_leading
    (h : Vanishes (center z P) (center z (G*Q^p)) m N i)
    (hg : (border G).eval z ≠ 0) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) (center z P) (-((a:ℤ)*m)))
    (hq : Bound (inward a b) (center z Q) (-((a:ℤ)*n)))
    (he : b*i+a*(m-1) = a*(p*n)) (hn : a*m+(a*(p*n)+1) ≤ b*N)
    (hd : (initialCol (center z P) a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = 0 ∧
      initialCol (center z P) a b m ∣ (initialCol (center z Q) a b n)^p - R := by
  have hg' : Bound (inward a b) (center z G) (-((a:ℤ)*↑(0:ℕ))) := by
    simpa using nonpos (center z G) a b
  obtain ⟨hu,hl⟩ := hg'.initial_mul (hq.inward_power p)
  rw [zero_add] at hu hl
  rw [Vanishes,map_mul,map_pow] at h
  obtain ⟨T,ht,ht',hdiv⟩ := h.leading hm ha hb hp hu he hn hd
  rw [hl,initial_unit G ha hb,hq.initial_power] at hdiv
  let c := (border G).eval z
  refine ⟨T*C c⁻¹,by rw [degree_mul_C (inv_ne_zero hg)]; exact ht,by
    rw [coeff_mul_C,ht',zero_mul,zero_mul],?_⟩
  convert dvd_mul_of_dvd_left hdiv (C c⁻¹) using 1
  rw [sub_mul,mul_right_comm,← map_mul,mul_inv_cancel₀ hg,map_one,one_mul]

end J2.Residue
