module

public import J2.Seven360.Proper
public import J2.Octuple.Eight
public import J2.Seven348.Triple.Marks

/-! # Both parity blocks of a sevenfold angular sequence are invertible -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Check OneSixtyEight.Seven TwoTwentyEight.Angular
open Octuple (four)

omit [IsAlgClosed K] in
theorem first_det {σ : ℕ → K} (h : Frame σ) (he : value σ 257 = value σ 263) :
    value σ 257*value σ 269-value σ 263^2 ≠ 0 := by
  intro hh
  rw [← he,sq,← mul_sub] at hh
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.fourth)
  have hs := saturated h he
  have ht := hs.identity angle_ok
  have hr := hs.identity l6_ok
  rw [Horner.encode_eval] at ht
  rw [Horner.linear_eval,hq] at hr
  norm_num [angleCoef,l6Coef,Horner.val] at ht hr
  apply (show (1552658298568704:K) ≠ 0 by norm_num)
  linear_combination
    (-6373835*value σ 257^3+323333296*value σ 257^2-3766051342*value σ 257-5899467912)*ht +
    (-335465*value σ 257^4+17207684*value σ 257^3-216496848*value σ 257^2+
      68349872*value σ 257-1488466176)*hr

def ray (Z : Plane K) (z a : K) (i : ℕ) : K :=
  if 2 ∣ i then a*entry (center z Z) (4+i/2) (6-i) else 0

omit [CharZero K] [IsAlgClosed K] in
theorem ray_det (Z : Plane K) (z a : K) :
    (four (ray Z z a)).det =
      (ray Z z a 0*ray Z z a 4-ray Z z a 2^2)*(ray Z z a 2*ray Z z a 6-ray Z z a 4^2) := by
  rw [four,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply]
  norm_num [ray,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem Grid.angular (c : Grid P Q Z s) (h : Sites b P Q f J s M) (hz : z ∈ s) (ha : a ≠ 0) :
    ray Z z a 0 ≠ 0 ∧ ray Z z a 2 ≠ 0 ∧ (four (ray Z z a)).det ≠ 0 := by
  let ε := (derivative (nodes s)).eval z
  have hn : ε ≠ 0 := nodes_simple hz
  obtain ⟨d,σ,t⟩ := (c.site h hz rfl).normalize
  let α := a*ε^14*M.eval z
  have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hn)) (h.unit z hz)
  have hv (i : ℕ) (hi : i ≤ 3) :
      ray Z z a (2*i) = α*d^(4+i)*value σ (label (32+(4+i))) := by
    have he := t.quotient (4+i) (6-2*i) (by omega)
    rw [entry_scale] at he
    rw [ray,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by decide)]
    change (ε^7)⁻¹ * _ = ε^7*M.eval z*d^(4+i)*_ at he
    field_simp at he
    unfold α
    linear_combination a*he
  have h₀ : ray Z z a 0 = α*d^4*value σ 257 := hv 0 (by decide)
  have h₁ : ray Z z a 2 = α*d^5*value σ 263 := hv 1 (by decide)
  have h₂ : ray Z z a 4 = α*d^6*value σ 269 := hv 2 (by decide)
  have h₃ : ray Z z a 6 = α*d^7*value σ 271 := hv 3 (by decide)
  rw [ray_det,h₀,h₁,h₂,h₃]
  refine ⟨mul_ne_zero (mul_ne_zero hα (pow_ne_zero _ t.dn)) t.frame.fourth,
    mul_ne_zero (mul_ne_zero hα (pow_ne_zero _ t.dn)) t.frame.fifth,mul_ne_zero ?_ ?_⟩
  · intro he
    apply first_det t.frame t.same
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 10 t.dn))
    linear_combination he
  intro he
  apply (show value σ 263*value σ 271 ≠ value σ 269*value σ 269 from t.frame.det)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 12 t.dn))
  linear_combination he

end J2.Seven360
