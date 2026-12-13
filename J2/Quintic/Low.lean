module

public import J2.Quintic.Balance

/-! # The four lowest equations on the reduced critical value -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Quintic

variable {K : Type*} [Field K] {i : ℕ} {f g h : Polynomial K} {J u : K}

private theorem coeff_mul_zero (f g : Polynomial K) :
    (f*g).coeff 0 = f.coeff 0*g.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

theorem side (hi : 0 < i) (hf : ∀ j, 0 < j → j < i → f.coeff j = 0) (g : Polynomial K) :
    (f*g).coeff i = f.coeff 0*g.coeff i + f.coeff i*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k),
    Finset.sum_range_succ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hi),
    Nat.sub_zero,Nat.sub_self]
  intro j hj hj₀
  rw [hf j (Nat.pos_of_ne_zero hj₀) (Finset.mem_range.mp hj),zero_mul]

theorem side_eq (hi : 0 < i) (hf : ∀ j, 0 < j → j < i → h.coeff j = 0)
    (he : X^4 ∣ flow 4 h*(30*h^2-C J)+16*C J*h) (hl : i < 4) :
    ((360-30*(i:K))*h.coeff 0^2+(12+(i:K))*J)*h.coeff i = 0 := by
  have hp (j : ℕ) (hj : 0 < j) (hl : j < i) : (flow 4 h).coeff j = 0 := by
    rw [flow_coeff,hf _ hj hl,mul_zero]
  have hh := X_pow_dvd_iff.mp he i hl
  rw [coeff_add,side hi hp,flow_coeff,flow_coeff,coeff_sub,
    coeff_ofNat_mul,sq,side hi hf,coeff_C_of_ne_zero hi.ne',coeff_sub,
    coeff_ofNat_mul,coeff_mul_zero,coeff_C_zero,mul_assoc 16,coeff_ofNat_mul,coeff_C_mul] at hh
  push_cast at hh
  linear_combination hh

variable [CharZero K]

theorem regular (hj : J ≠ 0) (h : u*(10*u^2+J) = 0) (hi : i < 4) :
    (360-30*(i:K))*u^2+(12+(i:K))*J ≠ 0 := by
  rcases mul_eq_zero.mp h with h|h
  · rw [h]
    interval_cases i <;> norm_num [hj]
  have hu : u ≠ 0 := by intro hz; apply hj; simpa [hz] using h
  intro he
  apply mul_ne_zero (show 240-40*(i:K) ≠ 0 by interval_cases i <;> norm_num)
    (pow_ne_zero 2 hu)
  linear_combination he - (12+i)*h

theorem low_zero (hj : J ≠ 0) (he : X^4 ∣ flow 4 h*(30*h^2-C J)+16*C J*h)
    (hi : 0 < i) (hl : i < 4) : h.coeff i = 0 := by
  have hh := X_pow_dvd_iff.mp he 0 (by decide)
  rw [coeff_add,coeff_mul_zero,flow_coeff,coeff_sub,coeff_ofNat_mul,sq,coeff_mul_zero,
    coeff_C_zero,mul_assoc 16,coeff_ofNat_mul,coeff_C_mul] at hh
  push_cast at hh
  have ht : h.coeff 0*(10*h.coeff 0^2+J) = 0 := by linear_combination hh/12
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hu := side_eq hi (fun j hj hji => ih j hji hj (hji.trans hl)) he hl
    exact (mul_eq_zero.mp hu).resolve_left (regular hj ht hl)

theorem Balance.zero_five {A H L q : Polynomial K} {b t : K} (s : Balance H A L q J b t) :
    H.coeff 5 = 0 := by
  obtain ⟨Y,hy⟩ := s.split
  have ht := low_zero s.jn (s.low hy) (i := 3) (by decide) (by decide)
  rw [hy,show 5 = 3+2 by rfl,coeff_X_pow_mul,ht]

end J2.Quintic
