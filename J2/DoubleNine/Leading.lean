module

public import J2.DoubleNine.Input
public import J2.OneNinetySix.Scale

/-! # The same cubic controls both leading rows after inversion -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Cover OneForty Residue Sixfold OneNinetySix

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {L : K[X]}
    {a b t c d k J α : K} {e n : ℕ}

def factor (a : K) := -(a^2)⁻¹*(2*a)

theorem factor_ne (ha : a ≠ 0) : factor a ≠ 0 := by simp [factor,ha]

theorem read_top (h : OneNinetySix.Side P e a t b c d) (ha : a ≠ 0) (he : e = 3*n)
    (hs : Shape (moved t c k e (result a t b e P)) e c k)
    (hα : α ≠ 0) (hp : border (Cluster.focus 9 4 (e*3) (near a t b P)) =
      C α*(X * expand K 4 L)^n) (hn : 0 < n) :
    border (dilate 1 (a*factor a^4) (α*factor a^e)⁻¹
      (moved t c k e (result a t b e P))) = (X*L)^n := by
  have hκ := factor_ne ha
  have hb : border (moved t c k e (result a t b e P)) =
      border (flip 4 e (result a t b e P)) := by simp [moved,drift,border_subst]
  have hr := read_cover h.cover ha (by decide : 1 < 4*2) (n := e) (m := 27*e) (by omega)
    (show zoom (4*2+1) 4 (near a t b P) = _ from zoom_eq (a := 9) (b := 4) h.low)
  have hr' := (h.region ha (by omega)).bound
  have hh (i j : ℕ) (he' : e+j = 4*i) :
      (C α*(X * expand K 4 L)^n).coeff j =
        entry (flip 4 e (result a t b e P)) 0 i * a^i * factor a^j := by
    rw [entry_flip hr' (j := j) (by omega),← hp,Cluster.focus,
      show (↑(9:ℕ):ℤ)*↑(e*3:ℕ) = ↑(27*e:ℕ) by omega]
    exact hr.coeff i j (by rw [wt_dir,idx_left,idx_right]; omega)
  rw [mul_pow] at hh ⊢
  ext i
  rw [border_coeff,← entry,entry_dilate,pow_zero,one_mul]
  rcases lt_or_ge i n with hi|hi
  · rw [coeff_X_pow_mul',ite_eq_right (by omega)]
    by_cases hl : 4*i < e
    · rw [hs.bottom hl,mul_zero]
    rw [entry,← border_coeff,hb,border_coeff,← entry]
    have hg := hh i (4*i-e) (by omega)
    rw [coeff_C_mul,coeff_X_pow_mul',ite_eq_right (by omega),mul_zero] at hg
    have hv := (mul_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_right
      (pow_ne_zero _ hκ))).resolve_right (pow_ne_zero _ ha)
    rw [hv,mul_zero]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hg := hh (n+l) (l*4+n) (by omega)
  rw [coeff_C_mul,← map_pow,coeff_X_pow_mul,coeff_expand_mul (by decide)] at hg
  rw [Nat.add_comm n l,coeff_X_pow_mul,entry,← border_coeff,hb,border_coeff,← entry,
    Nat.add_comm l n, mul_assoc]
  have hx := mul_ne_zero hα (pow_ne_zero e hκ)
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel_left₀ hx]
  rw [show α*factor a^e*(L^n).coeff l = α*(L^n).coeff l*factor a^e by ring,hg]
  rw [he,show l*4 = 4*l by omega]
  simp only [mul_pow,pow_add,pow_mul]
  ring

end J2.DoubleNine
