module

public import J2.Residue.SwitchedDelay
public import J2.Residue.ScaleZero

/-! # Taking a weighted power through a split with an optional linear shift -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {v α : K}
    {a b m n N M i j p q l : ℕ}

theorem Value.weighted_child (hv : Value P (y K^q*Q^p) m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hj : j+(a*q+a*n*p) = b*i+a*(m-1)) (ht : a*m+(a*q+a*n*p+M) ≤ b*N) :
    AtIndex (focus a b m P) (y K^q*(focus a b n Q)^p) m M j v := by
  refine hv.zoom_to hm ha hb hp (n := a*q+a*n*p) ?_ hj ht
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_pow,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
    zoom_eq hq,mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add,focus,
    ← Nat.cast_mul,mul_mul_mul_comm]

theorem AtIndex.normalize_child (hv : AtIndex P (y K^q*Q^p) m N i 0)
    (hα : α ≠ 0) (β : K) :
    AtIndex (MvPolynomial.C α*P) (y K^q*(MvPolynomial.C β*Q)^p) m N i 0 := by
  rw [mul_pow,← map_pow,mul_left_comm]
  exact hv.scale_zero hα _

theorem Value.child_after_shift (hv : Value P (y K^q*Q^p) m N i v) (hn : v ≠ 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (z : K)
    (hp : Bound (inward a b) (subst (x K) (shiftY 1 z) P) (-((a:ℤ)*m)))
    (hq : Bound (inward a b) (subst (x K) (shiftY 1 z) Q) (-((a:ℤ)*n)))
    (hl : l ≤ min a b*q) (ht : a*m+(l+a*n*p+M) ≤ b*N) :
    ∃ j W, j+(l+a*n*p) = b*i+a*(m-1) ∧
      AtIndex (focus a b m (subst (x K) (shiftY 1 z) P))
        (W*(focus a b n (subst (x K) (shiftY 1 z) Q))^p) m M j v := by
  have hh := hv.shift hm (by decide : 0 < 1) z
  rw [map_mul,map_pow,map_pow,subst_y] at hh
  refine hh.power_child hn hm ha hb hq hp ?_ ht
  have hd := zoom_at_zero (G := shiftY 1 z) (by simp [shiftY]) (min_le_left a b) (min_le_right a b)
  rw [map_pow]
  exact (pow_dvd_pow _ hl).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _)

end J2.Residue
