module

public import J2.Split360.Nine.Rescale
public import J2.Split360.Integrate

/-! # A regular primitive of the first negative row -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}
variable [CharZero K]

theorem regular_pair (hb : b ≠ 0) :
    RegularEquation (pair b) (-(2*derivative (pair b))) := by
  intro z hz n _ h
  have ht : (n:K)+2 ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
  have hd : (derivative (pair b)).eval z ≠ 0 := by
    simp [pair] at hz
    rcases hz with rfl|he
    · simpa [pair] using hb
    have he' := sub_eq_zero.mp he
    subst z
    simpa [pair] using hb
  rw [eval_neg,eval_mul,eval_ofNat] at h
  exact mul_ne_zero ht hd (by linear_combination h)

theorem reduce_primitive [IsAlgClosed K] (hr : RegularEquation D (-(2*derivative D)))
    (hd : D ≠ 0) (hk : 90 ≤ k)
    (h : 6*(D*derivative f)-((k:K[X])*6-90)*(derivative D*f) = -7*C J*D*p)
    (he : D^21*p=D^k*(D^3*L)) :
    ∃ q, D*derivative q+(-(2*derivative D))*q= -7*C J*L := by
  have hu : D*p = D^(k-17)*L := by
    apply mul_left_cancel₀ (pow_ne_zero 20 hd)
    rw [← mul_assoc,← pow_succ,he,← mul_assoc,← pow_add,← mul_assoc,← pow_add,
      show k+3=20+(k-17) by omega]
  rw [mul_assoc _ D p,hu] at h
  apply hr.integrate (pow_ne_zero (k-17) hd) (N:=6*f)
  rw [derivative_mul,derivative_ofNat,zero_mul,zero_add]
  have ht := scaled_derivative_pow D (k-17)
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at ht
  linear_combination D^(k-17)*h - 6*f*ht

theorem Board.primitive [IsAlgClosed K] (h : Board P Q T b u v J) (hn : Normalized P b u F)
    (he : term 6 36 (translateY f F) 7=pair b^3*L) :
    ∃ q, pair b*derivative q+(-(2*derivative (pair b)))*q= -7*C J*L := by
  have ht := h.chart.first
  rw [← pow_mul,show 30*3=90 by decide] at ht
  obtain ⟨k,W,V,hk,hw,hd,hv⟩ := sixth_primitive (pair_ne b) ht h.chart.equation
  have hp := hn.warped (h.horizontal.minimal.horizontal h.horizontal.left).bound
  have hh := rescaled hn.monic (pair_ne b) hk hw hp hd
  rw [← translate_seventh hn.monic f,he] at hh
  exact reduce_primitive (regular_pair h.left) (pair_ne b) hk hv hh

end J2.Split360.Nine
