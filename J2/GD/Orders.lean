module

public import J2.GD.Negative

/-! # Finite poles of the negative clock -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f N D : Polynomial K} {m n : ℕ} {c z : K}

theorem dvd_of_orders [IsAlgClosed K] {p q : Polynomial K} (hp : p ≠ 0)
    (h : ∀ z : K, p.rootMultiplicity z ≤ q.rootMultiplicity z) : p ∣ q := by
  classical
  apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp
  rw [Multiset.le_iff_count]
  intro z
  rw [count_roots,count_roots]
  exact h z

theorem prime_eval (hr : IsRelPrime N D) (hz : D.IsRoot z) : N.eval z ≠ 0 :=
  fun he => not_isUnit_X_sub_C z (hr (dvd_iff_isRoot.mpr he) (dvd_iff_isRoot.mpr hz))

namespace Negative

variable [CharZero K]

/-- A pole of order j forces μ times the original multiplicity to equal j. -/
theorem at_order (h : Negative m n f N D c) (hz : N.eval z ≠ 0) :
    m*f.rootMultiplicity z = n*D.rootMultiplicity z := by
  obtain ⟨g,hg,hg'⟩ := order_factor h.nz z
  obtain ⟨t,ht,ht'⟩ := order_factor h.denom z
  let L := X-C z
  let e := f.rootMultiplicity z
  let d := D.rootMultiplicity z
  let A := (e:Polynomial K)*g+L*derivative g
  let B := (d:Polynomial K)*t+L*derivative t
  have hA : L*derivative f = L^e*A := at_order_derivative hg
  have hB : L*derivative D = L^d*B := at_order_derivative ht
  change f = L^e*g at hg
  change D = L^d*t at ht
  have he : n*g*(L*derivative N*t-N*B)+m*A*N*t = C c*L*g*t*D := by
    have hl := X_sub_C_ne_zero z
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e hl) (pow_ne_zero d hl))
    change L^e*L^d*_ = L^e*L^d*_
    calc
      _ = n*f*(L*derivative N*D-N*(L*derivative D))+m*(L*derivative f)*N*D := by
        rw [hA,hB,hg,ht]; ring
      _ = C c*L*f*D^2 := by linear_combination L*h.eqn
      _ = _ := by rw [hg,ht]; ring
  have h₀ := congrArg (eval z) he
  simp [A,B,L] at h₀
  have h₁ : ((m:K)*e) = (n:K)*d := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hg' ht') hz)
    linear_combination h₀
  exact_mod_cast h₁

theorem pole (h : Negative m n f N D c) (hr : IsRelPrime N D)
    (hz : 0 < D.rootMultiplicity z) :
    0 < f.rootMultiplicity z ∧ m*f.rootMultiplicity z = n*D.rootMultiplicity z := by
  have he := h.at_order (prime_eval hr ((rootMultiplicity_pos h.denom).mp hz))
  exact ⟨Nat.pos_of_mul_pos_left (he.symm ▸ Nat.mul_pos h.den hz),he⟩

theorem divides [IsAlgClosed K] (h : Negative m n f N D c) (hr : IsRelPrime N D) :
    D^n ∣ f^m := by
  apply dvd_of_orders (pow_ne_zero n h.denom)
  intro z
  rw [order_pow h.denom,order_pow h.nz]
  by_cases hz : 0 < D.rootMultiplicity z
  · exact (h.pole hr hz).2.ge
  · rw [Nat.eq_zero_of_not_pos hz,mul_zero]; exact Nat.zero_le _

end Negative
end J2.GD
