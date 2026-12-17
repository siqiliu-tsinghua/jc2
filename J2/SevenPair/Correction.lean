module

public import J2.SevenPair.Moments

/-! # Undoing the other denominator through the second layer -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

open MvPolynomial

/-- Truncated inverse of the sixth power belonging to the other point. -/
def unitPart (ε : K) : Plane K := 1-C (6*ε)*y K

def atPoint (z ε : K) (Z : Plane K) := unitPart ε*center z Z

theorem unit_identity (e : EndPoint z ε) :
    ∃ G : Plane K, unitPart ε*center z (both K) = y K^6+y K^8*G := by
  rw [both_at e]
  refine ⟨-21-70*C ε*y K-105*y K^2-84*C ε*y K^3-35*y K^4-6*C ε*y K^5,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [unitPart,map_mul,map_neg,map_one,map_ofNat] <;> ring

theorem below (h : Bound (inward 2 5) P (-(k:ℤ))) (hi : 5*i+2*j < k) :
    entry P i j = 0 := by
  by_contra he
  have := h _ (mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right] at this
  omega

theorem at_bound (h : Bound (inward 2 5) (center z Z) (-(k:ℤ))) (ε : K) :
    Bound (inward 2 5) (atPoint z ε Z) (-(k:ℤ)) :=
  ((nonpos _ 2 5).mul h).mono (by omega)

theorem at_entry (i j : ℕ) (z ε : K) (Z : Plane K) :
    entry (atPoint z ε Z) i (j+1) = entry (center z Z) i (j+1)-6*ε*entry (center z Z) i j := by
  rw [atPoint,unitPart,sub_mul,one_mul,mul_assoc,entry_sub,entry_scale,← slice_coeff,
    ← slice_coeff,← slice_coeff,slice_y_mul]

theorem at_first (h : Bound (inward 2 5) (center z Z) (-(k:ℤ))) (ε : K)
    (hj : 5*i+2*(j+1) ≤ k+1) :
    entry (atPoint z ε Z) i (j+1) = entry (center z Z) i (j+1) := by
  rw [at_entry,below h (by omega : 5*i+2*j < k),mul_zero,sub_zero]

theorem at_quotient (e : EndPoint z ε) (hd : x K^n ∣ both K*P-Q*Z)
    (hp : Bound (inward 2 5) (center z P) (-(k:ℤ)))
    (hi : i < n) (hj : 6 ≤ j) (hu : 5*i+2*j ≤ k+14) :
    entry (center z P) i (j-6) = entry (center z Q*atPoint z ε Z) i j := by
  obtain ⟨G,hg⟩ := unit_identity e
  have hh := map_dvd (center z) hd
  simp only [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul] at hh
  have hn := x_dvd_entry (dvd_mul_of_dvd_left hh (unitPart ε)) hi j
  rw [sub_mul,mul_right_comm,mul_comm (center z (both K)),hg,add_mul,
    mul_right_comm (center z Q),mul_assoc (center z Q),
    entry_sub,entry_add] at hn
  have hb : Bound (inward 2 5) (y K^8*G*center z P) (-((k+16:ℕ):ℤ)) :=
    ((((bound_y K _).pow 8).mul (nonpos _ 2 5)).mul hp).mono (by norm_num)
  rw [below hb (by omega : 5*i+2*j < k+16),add_zero,sub_eq_zero] at hn
  rw [atPoint,← hn,← slice_coeff,← slice_coeff,← Moment.slice_y (center z P) 6 (j-6),Nat.sub_add_cancel hj]

open Polynomial in
theorem Cleared.interpolate [CharZero K] [IsAlgClosed K] (c : Cleared P Q A B)
    (h : Regular P Q f J) :
    entry (atPoint 0 (-1) A) 4 4 =
      2*entry (atPoint 0 (-1) A) 4 3-entry (atPoint 1 1 A) 4 3 ∧
    entry (atPoint 1 1 A) 4 4 =
      entry (atPoint 0 (-1) A) 4 3-2*entry (atPoint 1 1 A) 4 3 := by
  obtain ⟨F,L,hd,he⟩ := c.affine h
  have hv : coeffX A 4 = span K^3*(F+span K^3*L) := by rw [he]; ring
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have h₀ := (c.local_bounds h.toTwoEnds e₀).1
  have h₁ := (c.local_bounds h.toTwoEnds e₁).1
  rw [at_first (k := 26) (j := 2) h₀ (-1) (i := 4) (by decide),
    at_first (k := 26) (j := 2) h₁ 1 (i := 4) (by decide),
    at_entry 4 3,at_entry 4 3,e₀.next hv,e₁.next hv,e₀.value hv,e₁.value hv,low_terms hd]
  norm_num [span,Polynomial.derivative_mul,Polynomial.derivative_pow]
  constructor <;> ring

end J2.SevenPair
