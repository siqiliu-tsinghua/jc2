module

public import J2.FourHundred.FifteenTwoRead
import J2.Residue.FirstIndex
import J2.Double.Normalize

/-! # Rescaling the two columns of the triple angle independently -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def scaled (u : K) (P : Plane K) := MvPolynomial.C u⁻¹*P

theorem rescale (ha : Strip P 6) (hb : Strip Q 15)
    (hp : entry P 0 6 = a) (hq : entry Q 0 15 = b) (hu : a ≠ 0) (hv : b ≠ 0)
    (hj : localJac 8 20 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    Data (scaled a P) (scaled b Q) (a⁻¹*b⁻¹*J) := by
  refine ⟨?_,?_,?_,?_,?_,mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hv)) hn⟩
  · intro j i he
    rw [scaled,entry_scale,ha j i he,mul_zero]
  · intro j i he
    rw [scaled,entry_scale,hb j i he,mul_zero]
  · rw [scaled,entry_scale,hp,inv_mul_cancel₀ hu]
  · rw [scaled,entry_scale,hq,inv_mul_cancel₀ hv]
  · rw [scaled,scaled,localJac_scale,hj,← map_mul]

theorem ratio (hu : a ≠ 0) (hv : b ≠ 0) (h : AtIndex (P^2) Q 12 n i v) :
    AtIndex ((scaled a P)^2) (scaled b Q) 12 n i (a^2/b*v) := by
  have hs := h.scale (pow_ne_zero 2 (inv_ne_zero hu)) b⁻¹
  rw [scaled,scaled,mul_pow]
  rw [map_pow] at hs
  convert hs using 1
  field_simp

structure Signals (P Q : Plane K) (l k J : K) : Prop where
  reads : ∃ m : K, 25*l^3*m^4 = -5*J/4 ∧
    (∀ v, AtIndex (P^2) Q 12 8 2 v → v = 0) ∧
    (∀ v, AtIndex (P^2) Q 12 8 7 v → 11*v = -5*k*m) ∧
    (∀ v, AtIndex (P^2) (y K*Q) 12 8 0 v → v = m)

variable [CharZero K]

theorem signals (ha : Strip P 6) (hb : Strip Q 15)
    (hp : entry P 0 6 = a) (hq : entry Q 0 15 = b) (hu : a ≠ 0) (hv : b ≠ 0)
    (hk : entry P 7 7 = a*k) (hj : localJac 8 20 P Q = MvPolynomial.C (5*J)) (hn : J ≠ 0) :
    Signals P Q (a^3/b) k J := by
  have h := rescale ha hb hp hq hu hv hj (by simp [hn])
  obtain ⟨c,hc,he,hl,hr⟩ := h.initial
  have ht : entry (scaled a P) 7 7 = k := by rw [scaled,entry_scale,hk,inv_mul_cancel_left₀ hu]
  refine ⟨b/a^2*(c/2),?_,?_,?_,?_⟩
  · field_simp at he ⊢
    linear_combination 4*he
  · intro v g
    exact (mul_eq_zero.mp (second h (ratio hu hv g) (by decide))).resolve_left
      (div_ne_zero (pow_ne_zero _ hu) hv)
  · intro v g
    have he := seventh h hc hl hr ht (ratio hu hv g) (by decide)
    field_simp at he ⊢
    linear_combination he
  · intro v g
    have hs := ratio hu hv g
    rw [show scaled b (y K*Q) = y K*scaled b Q by unfold scaled; ring] at hs
    have he := first h hl hr hs (by decide)
    field_simp at he ⊢
    linear_combination he

end J2.FourHundred.FifteenTwo.Jet
