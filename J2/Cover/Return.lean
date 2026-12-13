module

public import J2.Cover.Axis
public import J2.Parabolic.Eval

/-! # Descending any cyclic column of bounded ordinary degree -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial TwoRoots

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {m n v i j : ℕ} {J : K}

structure Cyclic (P : Plane K) (v m : ℕ) : Prop where
  parity : Congruent P v m
  bound : Bound ordinary P m

def lower (v m : ℕ) (P : Plane K) := deflateY v (turn m P)

def back (v m : ℕ) (P : Plane K) := reindex (dir 1 v) m 1 (lower v m P)

namespace Cyclic

theorem lower_bound (h : Cyclic P v m) : Bound (dir 1 v) (lower v m P) m := by
  have ht : Bound (dir 1 1) (turn m P) m := by
    intro l hl
    obtain ⟨d,hd,rfl⟩ := turn_hit hl
    have hu := h.bound _ hd
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hu),wt_ordinary,
      degree_pair]
    omega
  simpa [lower] using deflate_level (v := v) ht (fun _ hd => h.parity.turn h.bound hd)

theorem back_bound (h : Cyclic P v m) : Bound (dir 1 v) (back v m P) m :=
  h.lower_bound.invert_level

theorem back_at (h : Cyclic P v m) (f : K →+* L) {u s : L}
    (hu : u ≠ 0) (hs : s ≠ 0) :
    atPair f (s/u) (u^v)⁻¹ (back v m P) = (u^m)⁻¹ * atPair f u s P := by
  rw [back,at_reindex h.lower_bound f (div_ne_zero hs hu),dir_zero,dir_one,zpow_natCast,
    zpow_neg_one,inv_div,zpow_neg,zpow_natCast,
    show ((s/u)^v)⁻¹*(u^v)⁻¹ = (s⁻¹)^v by rw [div_pow,inv_div,inv_pow]; field_simp]
  have he : atPair f (u/s) ((s⁻¹)^v) (lower v m P) =
      atPair f (u/s) s⁻¹ (turn m P) := by
    conv_rhs => rw [← inflate_deflate (v := v) (fun _ hd => h.parity.turn h.bound hd),
      inflateY,at_subst,at_x,map_pow,at_y]
    rfl
  rw [he,Parabolic.turn_at h.bound f u hs,div_pow]
  field_simp

private theorem undo (hp : Bound (dir 1 v) P m) (hq : Bound (dir 1 v) Q n)
    (he : localJac m n P Q = C J*(x K^i*y K^j))
    (hd : m+n = i+v*(j+1)+1) :
    jac (reindex (dir 1 v) m 1 P) (reindex (dir 1 v) n 1 Q) = C J*y K^j := by
  have hw : dir 1 v = inward (-(v:ℤ)) (-1) := by funext w; simp [inward]
  rw [hw] at hp hq ⊢
  have ht := reindex_inward hp hq m n
  have h₁ : ((m:ℤ)+n+ -↑v - -(-1*↑i+ -↑v*↑j)).toNat = 1 := by
    rw [← Nat.cast_add,hd,Nat.mul_add,mul_one]
    push_cast
    rw [neg_mul (v:ℤ)]
    omega
  rw [he,show ((-1:ℤ):Plane K)*(C J*(x K^i*y K^j)) = monomial (idx i j) (-J) by
    rw [monomial_pair,idx_left,idx_right,Int.cast_neg,Int.cast_one,map_neg]; ring,
    reindex_term,wt_inward,idx_left,idx_right,h₁,pow_one,map_neg,
    show (-1:ℤ)*m+m = 0 by omega,show (-1:ℤ)*n+n = 0 by omega] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  simp only [jac,localJac,radial,Int.cast_zero] at ht ⊢
  linear_combination -ht

theorem source [CharZero K] (hp : Cyclic P v m) (hq : Cyclic Q v n) (hv : 0 < v)
    (he : localJac m n P Q = C J*x K^i) (hd : m+n = i+v*(j+1)+1) :
    jac (back v m P) (back v n Q) = C (-J/v)*y K^j := by
  have hh := turn_source_pow (m := v*j+(v-1)) hp.bound hq.bound he (by
    rw [Nat.mul_add,mul_one] at hd; omega)
  exact undo hp.lower_bound hq.lower_bound (source_deflate hv
    (fun _ hd => hp.parity.turn hp.bound hd) (fun _ hd => hq.parity.turn hq.bound hd) hh) hd

end Cyclic
end J2.Cover
