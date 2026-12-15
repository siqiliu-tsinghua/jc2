module

public import J2.MomentOrder.Pick

/-! # Transport of all lower moments under a Newton substitution -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical
variable {a b n : ℕ}

/-- The index loss from dividing out the smaller powers is strictly
less than that for the top power. -/
theorem Initial.zoomed (h : Initial P Q B k N i d) (hk : 0 < k)
    (he : border B = X^k) (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hh : a*k+(a*d+n) ≤ b*N)
    (hj : b*i+a*(k-1) = j+a*d) :
    Initial (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (zoom a b Q)
      (reindex (inward a b) (-((a:ℤ)*k)) 1 B) k n (j+1) d := by
  intro q hq
  obtain ⟨S,hS,hv⟩ := h _ hq
  have hl := Nat.mul_lt_mul_of_pos_left hq ha
  have hu := hS.zoom hk he ha hb hw (show a*k+(a*q+n) ≤ b*N by omega)
  rw [map_mul,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,mul_assoc] at hu
  obtain ⟨T,hT,ht⟩ := hu.unpad
  have hd : X^i ∣ slice S (k-1) := X_pow_dvd_iff.mpr
    fun p hp => (slice_coeff ..).trans (hv p hp)
  have hv' : X^(b*i+a*(k-1)) ∣ slice (zoom a b S) (k-1) := by
    have hz := map_dvd (Polynomial.expand K b) hd
    rw [map_pow,expand_X,← pow_mul] at hz
    rw [slice_zoom,add_comm,pow_add]
    exact mul_dvd_mul (dvd_refl _) hz
  refine ⟨T,hT,fun r hr => ?_⟩
  rw [← entry_pad _ _ _ (a*q),← ht,← slice_coeff]
  exact X_pow_dvd_iff.mp hv' _ (by omega)

theorem shift (h : ((E:ℤ)+i-F)*k < ((d:ℤ)+1)*E)
    (hk : 0 < k) (hb : 0 < b) (hle : a*k ≤ b*E) (hj : b*i+a*(k-1) = j+a*d) :
    ((↑(b*E-a*k:ℕ):ℤ)+↑j-↑(b*F:ℕ))*k < ((d:ℤ)+1)*↑(b*E-a*k:ℕ) := by
  have he : (j:ℤ) = ↑(b*i+a*(k-1):ℕ)-↑(a*d:ℕ) := eq_sub_of_add_eq
    (by exact_mod_cast hj.symm)
  rw [he,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
  linear_combination (b:ℤ) * h

theorem restrict (h : ((E:ℤ)+i-F)*m < ((d:ℤ)+1)*E)
    (hk : 0 < k) (hj : j ≤ i) (he : (d+1)*k ≤ (q+1)*m) :
    ((E:ℤ)+j-F)*k < ((q:ℤ)+1)*E := by
  have hu : ((d:ℤ)+1)*k ≤ ((q:ℤ)+1)*m := by exact_mod_cast he
  have hv : ((E:ℤ)+j-F)*k*m < ((q:ℤ)+1)*E*m := by
    have hs := mul_lt_mul_of_pos_right h (Int.natCast_pos.mpr hk)
    have hl := mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg E)
    have ht := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hj)
      (mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg m))
    linear_combination hs + hl + ht
  exact lt_of_mul_lt_mul_right hv (Int.natCast_nonneg _)

end J2.MomentOrder
