module

public import J2.TwoHundred.Seven.Angular

/-! # Small polynomial quotients at the light center -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {T P : Plane K} {a : K} {g : Polynomial K} {n e i j : ℕ}

theorem move_border (T : Plane K) : border (move T) = border T := by
  simp [move,border_subst]

open MvPolynomial in
theorem move_diff (T : Plane K) :
    pderiv 0 (move T) = move (pderiv 0 T)+move (pderiv 1 T) := by
  simp [move,pderiv_subst,x,y]

theorem move_row (T : Plane K) (i : ℕ) :
    ((i:Polynomial K)+1)*coeffX (move T) (i+1) =
      coeffX (move (MvPolynomial.pderiv 0 T)) i+coeffX (move (MvPolynomial.pderiv 1 T)) i := by
  rw [← coeffX_dx,move_diff,coeffX_add]

theorem move_divisible [CharZero K] (h : ∀ j, j ≤ n → g^(n-j) ∣ coeffX T j) (hi : i ≤ n) :
    g^(n-i) ∣ coeffX (move T) i := by
  induction i generalizing T n with
  | zero =>
    rw [coeffX_zero,move_border,← coeffX_zero]
    exact h _ (by omega)
  | succ i ih =>
    obtain _|n := n
    · omega
    rw [Nat.succ_sub_succ_eq_sub,← dvd_C_mul (show (i:K)+1 ≠ 0 by
      exact_mod_cast (Nat.succ_ne_zero i)),map_add,map_natCast,map_one,move_row]
    apply dvd_add
    · apply ih _ (by omega : i ≤ n)
      intro j hj
      rw [coeffX_dx]
      apply dvd_mul_of_dvd_right
      simpa only [Nat.succ_sub_succ_eq_sub] using h (j+1) (by omega)
    · apply ih _ (by omega : i ≤ n)
      intro j hj
      rw [coeffX_dy]
      obtain ⟨q,hq⟩ := h j (by omega)
      rw [hq,show n+1-j = n-j+1 by omega,derivative_mul,derivative_pow_succ]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

theorem ExchangeData.vanish (h : ExchangeData e P T a g) (hi : i+2*j < 2*e) :
    entry T i j = 0 := by
  obtain ⟨q,hq,hh⟩ := h.light_dvd (show i ≤ 2*e by omega)
  rw [← coeffX_coeff,hq,coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  rw [hh _ (by omega),mul_zero]

variable [CharZero K]

theorem ExchangeData.quotient (h : ExchangeData e P T a g) (hi : i ≤ 2*e) :
    ∃ p : Polynomial K, p.natDegree ≤ e ∧ coeffX (move T) i = g^(2*e-i)*p := by
  have hv (j : ℕ) (hj : j ≤ 2*e) : g^(2*e-j) ∣ coeffX T j := by
    obtain ⟨p,hp,_⟩ := h.light_dvd hj
    exact ⟨_,hp⟩
  obtain ⟨p,hp⟩ := move_divisible hv hi
  refine ⟨p,?_,hp⟩
  by_cases hn : p = 0
  · simp [hn]
  have hb : (coeffX (move T) i).natDegree ≤ 7*e-3*i := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hu
    have hw := h.heavy_bound _ (MvPolynomial.mem_support_iff.mpr hu)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  rw [hp,natDegree_mul (pow_ne_zero _ h.gm.ne_zero) hn,natDegree_pow,h.gd] at hb
  omega

theorem ExchangeData.first_coeff (h : ExchangeData e P T a g) :
    ∀ i j : ℕ, i+3*j ≤ 7*e →
      (coeffX (Exchange.angle (↑(7*e:ℕ)) (move T)) i).coeff j =
        (coeffX (move T) j).coeff (7*e-i-3*j) := by
  intro i j hij
  rw [coeffX_coeff,coeffX_coeff,Exchange.angle_entry (k := 7*e-i-3*j) h.heavy_bound (by omega)]

omit [CharZero K] in
theorem move_succ (T : Plane K) (i j : ℕ) :
    (i+1:K)*entry (move T) (i+1) j =
      entry (move (MvPolynomial.pderiv 0 T)) i j + entry (move (MvPolynomial.pderiv 1 T)) i j := by
  have he := congrArg (fun F => entry F i j) (move_diff T)
  simpa only [entry_dx,entry_add,mul_comm] using he

omit [CharZero K] in
theorem move_zero (T : Plane K) (j : ℕ) : entry (move T) 0 j = entry T 0 j := by
  rw [← coeffX_coeff,← coeffX_coeff,coeffX_zero,move_border,coeffX_zero]

omit [CharZero K] in
theorem move_one (T : Plane K) (j : ℕ) :
    entry (move T) 1 j = entry T 1 j+(j+1:K)*entry T 0 (j+1) := by
  have h := move_succ T 0 j
  rw [move_zero,move_zero,entry_dx,entry_dy] at h
  simpa [mul_comm] using h

omit [CharZero K] in
theorem move_two (T : Plane K) (j : ℕ) :
    2*entry (move T) 2 j = 2*entry T 2 j+2*(j+1:K)*entry T 1 (j+1)+
      (j+1:K)*(j+2)*entry T 0 (j+2) := by
  have h := move_succ T 1 j
  simp only [move_one,entry_dx,entry_dy] at h
  push_cast at h
  linear_combination h

omit [CharZero K] in
theorem move_three (T : Plane K) (j : ℕ) :
    6*entry (move T) 3 j = 6*entry T 3 j+6*(j+1:K)*entry T 2 (j+1)+
      3*(j+1:K)*(j+2)*entry T 1 (j+2)+(j+1:K)*(j+2)*(j+3)*entry T 0 (j+3) := by
  have h := move_succ T 2 j
  have h₀ := move_two (MvPolynomial.pderiv 0 T) j
  have h₁ := move_two (MvPolynomial.pderiv 1 T) j
  simp only [entry_dx,entry_dy] at h₀ h₁
  push_cast at h h₁ h₀
  linear_combination 2*h+h₀+h₁

end J2.TwoHundred.Seven
