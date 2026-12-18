module

public import J2.Fourteen360.Rows

/-! # Reading the degree constraints as convolution equations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Polynomial

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

private theorem product (p q : Polynomial K) : (p*q).coeff = conv p.coeff q.coeff := by
  funext m
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => p.coeff u * q.coeff v)]
  rfl

private theorem reverse (P : Plane K) (k : ℕ) (hk : k ≤ 6) :
    (slice P (6-k)).coeff = rev 6 P k := by
  funext m
  rw [slice_coeff,rev,ite_eq_left hk]

private theorem square (h : Terminal 3 P) (m : ℕ) :
    (pair P).coeff m = Fourteen360.second (rev 6 P) m := by
  have he : slice P 6 = C (rev 6 P 0 0) := h.top
  rw [pair,he,coeff_sub,coeff_mul_C,← map_ofNat C,coeff_C_mul,
    ← map_ofNat C,coeff_C_mul,pow_two,product,second]
  rw [show ⇑(slice P 4).coeff = rev 6 P 2 from reverse P 2 (by decide),
    show ⇑(slice P 5).coeff = rev 6 P 1 from reverse P 1 (by decide)]

private theorem cube (h : Terminal 3 P) :
    (triple P).coeff = third (rev 6 P) := by
  have he : slice P 6 = C (rev 6 P 0 0) := h.top
  funext m
  rw [triple,he,← map_pow,coeff_add,coeff_sub,coeff_mul_C,coeff_mul_C,
    mul_assoc 18,← map_ofNat C,coeff_C_mul,← map_ofNat C,coeff_C_mul,
    ← map_ofNat C,coeff_C_mul,pow_succ (slice P 5) 2,sq (slice P 5),product,product,product,third]
  rw [show ⇑(slice P 3).coeff = rev 6 P 3 from reverse P 3 (by decide),
    show ⇑(slice P 4).coeff = rev 6 P 2 from reverse P 2 (by decide),
    show ⇑(slice P 5).coeff = rev 6 P 1 from reverse P 1 (by decide)]

private theorem cancel (L : K) (p : Polynomial K) :
    undo L (((1+C L*X)*p).coeff) = p.coeff := by
  rw [add_mul,one_mul,mul_assoc]
  funext m
  induction m with
  | zero => simp [undo]
  | succ m ih => rw [undo,ih,coeff_add,coeff_C_mul,coeff_X_mul,add_sub_cancel_right]

theorem Raw.quadratic (h : Raw P Q b e J) (hm : 5 ≤ m) :
    Fourteen360.second (rev 6 P) m = 0 := by
  rw [← square h.first]
  exact coeff_eq_zero_of_natDegree_lt (by have := h.degree; omega)

theorem Raw.cubic (h : Raw P Q b e J) (hm : 5 ≤ m) :
    undo b⁻¹ (undo b⁻¹ (third (rev 6 P))) m = 0 := by
  obtain ⟨U,hu,ht⟩ := h.factor
  rw [← cube h.first,ht,sq,mul_assoc,cancel,cancel]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end J2.Fourteen360
