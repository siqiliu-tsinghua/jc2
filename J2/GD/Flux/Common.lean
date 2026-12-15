module

public import J2.GD.Flux.Cancel

/-! # Cancellation at arbitrary root multiplicities in a shifted primitive -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {a b t : ℕ} {f W H : K[X]}

/-- The common power of the pole factor cancels from a shifted
logarithmic differential equation. No squarefreeness is needed. -/
theorem cancel_shift [IsAlgClosed K] (ha : 0 < a) (hf : f ≠ 0)
    (h : (a:K[X])*f*derivative W - ↑(a*t+b:ℕ)*derivative f*W = f^(t+1)*H) :
    ∃ U, (a:K[X])*f*derivative U - (b:K[X])*derivative f*U = f*H := by
  have hd : f^t ∣ W := by
    by_cases hw : W = 0
    · rw [hw]; exact dvd_zero _
    apply dvd_of_orders (pow_ne_zero _ hf)
    intro z
    rw [order_pow hf]
    by_contra! hn
    let m := f.rootMultiplicity z
    let n := W.rootMultiplicity z
    let L := X-C z
    obtain ⟨F,hF,hF'⟩ := order_factor hf z
    obtain ⟨G,hG,hG'⟩ := order_factor hw z
    have ht : L^(m+n)*((a:K[X])*F*((n:K[X])*G+L*derivative G) -
        ↑(a*t+b:ℕ)*((m:K[X])*F+L*derivative F)*G) = L^(m*(t+1))*(F^(t+1)*L*H) := by
      calc
        _ = (a:K[X])*f*(L*derivative W)-↑(a*t+b:ℕ)*(L*derivative f)*W := by
          rw [show L*derivative W = L^n*((n:K[X])*G+L*derivative G) from at_order_derivative hG,
            show L*derivative f = L^m*((m:K[X])*F+L*derivative F) from at_order_derivative hF,
            hF,hG,pow_add]
          unfold L m n
          ring
        _ = L*f^(t+1)*H := by linear_combination L*h
        _ = _ := by rw [hF,mul_pow,← pow_mul]; unfold L m; ring
    change n < t*m at hn
    have hh := eval_eq_zero_of_order_lt ht (by rw [mul_add,mul_one,mul_comm m t]; omega)
    have hl : a*n < (a*t+b)*m := by
      rw [add_mul,mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left hn ha).trans_le (Nat.le_add_right _ _)
    have hne := mul_ne_zero (mul_ne_zero hF' hG')
      (sub_ne_zero.mpr (show ((a*n:ℕ):K) ≠ ↑((a*t+b)*m:ℕ) by exact_mod_cast hl.ne))
    simp [L] at hh
    apply hne
    push_cast
    linear_combination hh
  obtain ⟨U,rfl⟩ := hd
  refine ⟨U,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero t hf)
  rw [derivative_mul,pow_succ,Nat.cast_add,Nat.cast_mul] at h
  linear_combination h - (a:K[X])*U*scaled_derivative_pow f t

end J2.GD
