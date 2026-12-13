module

public import J2.Parabolic.Transform

/-! # Evaluating the turned coordinates along the original quadratic chart -/

@[expose] public section
noncomputable section
namespace J2.Parabolic
open MvPolynomial TwoRoots

variable {K L : Type*} [Field K] [Field L] {P : Plane K} {e n : ℕ} {a t : K}

theorem turn_at (h : Bound ordinary P n) (f : K →+* L) (u : L) {s : L} (hs : s ≠ 0) :
    atPair f (u/s) s⁻¹ (turn n P) = (s^n)⁻¹ * atPair f u s P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he : (s⁻¹)^(n-wt ordinary m).toNat = (s^n)⁻¹ * (s^(m 0)*s^(m 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hm)),wt_ordinary,degree_pair,
      inv_zpow,zpow_sub₀ hs,zpow_natCast,zpow_natCast,pow_add,inv_div,div_eq_mul_inv,mul_comm]
  rw [turn_monomial,monomial_pair,idx_left,idx_right,map_mul,map_mul,map_pow,map_pow,
    at_C,at_x,at_y,he,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,div_pow]
  field_simp

theorem Piece.back_at (h : Piece P e a t) (f : K →+* L) {u s : L}
    (hu : u ≠ 0) (hs : s ≠ 0) :
    atPair f (s/u) (u^2)⁻¹ (back e P) = (u^(9*e))⁻¹*atPair f u s P := by
  rw [back,at_reindex h.lower_bound f (div_ne_zero hs hu),dir_zero,dir_one,zpow_natCast,
    zpow_neg_one,inv_div,zpow_neg,zpow_ofNat,
    show ((s/u)^2)⁻¹*(u^2)⁻¹ = (s⁻¹)^2 by field_simp]
  have he : atPair f (u/s) ((s⁻¹)^2) (lower e P) =
      atPair f (u/s) s⁻¹ (turn (↑(9*e:ℕ)) P) := by
    conv_rhs => rw [← inflate_deflate (v := 2) (fun _ hd => h.parity.turn h.bound hd),
      inflateY,at_subst,at_x,map_pow,at_y]
    rfl
  rw [he,turn_at h.bound f u hs,div_pow]
  field_simp

def W (a : K) : Plane K := C a+x K^2*y K
def S (a t : K) : Plane K := W a + C t*x K
def V (a : K) : Plane K := -C (a^2)⁻¹*(2*C a*y K+x K^2*y K^2)

theorem quadratic (ha : a ≠ 0) :
    x K^2*V a + C (a^2)⁻¹*W a^2 = 1 := by
  have hi : C (a^2)⁻¹*C a^2 = (1:Plane K) := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one]
  unfold V W
  linear_combination hi

theorem Piece.back_eval (h : Piece P e a t) (ha : a ≠ 0) :
    atPair (base K) (embed K (W a)/embed K (x K)) (embed K (V a)) (transformed a t e P) =
      (embed K (x K)^(9*e))⁻¹*embed K (subst (x K) (S a t) P) := by
  have hn : S a t ≠ 0 := by
    intro he
    have hh := congrArg border he
    simp [S,W,ha] at hh
  have hu := sx_ne K
  have hs := (map_ne_zero_iff _ (inj K)).mpr hn
  rw [transformed,change,at_subst,map_add,at_x,at_C,parabola,map_add,at_y,map_mul,at_C,map_pow,at_x,
    map_subst]
  have h₁ : embed K (W a)/embed K (x K)+base K t = embed K (S a t)/embed K (x K) := by
    simp only [S,map_add,map_mul,base,RingHom.comp_apply]
    field_simp
  have h₂ : embed K (V a)+base K (a^2)⁻¹*(embed K (W a)/embed K (x K))^2 =
      (embed K (x K)^2)⁻¹ := by
    have hv := congrArg (embed K) (quadratic ha)
    simp only [map_add,map_mul,map_pow,map_one] at hv
    simp only [base,RingHom.comp_apply]
    field_simp
    simp only [one_div]
    linear_combination hv
  rw [h₁,h₂,h.back_at _ hu hs]

def critical (e : ℕ) (P : Plane K) := reindex (inward 2 1) (-(8*(e:ℤ))) 1 P

theorem Piece.pole (h : Piece P e a t) (ha : a ≠ 0) :
    atPair (base K) (embed K (W a)/embed K (x K)) (embed K (V a)) (transformed a t e P) =
      (embed K (x K)^e)⁻¹*embed K (critical e (near a t P)) := by
  have hu := sx_ne K
  rw [h.back_eval ha,critical]
  have he : embed K (reindex (inward 2 1) (-(8*(e:ℤ))) 1 (near a t P)) =
      (embed K (x K)^(8*e))⁻¹*embed K (subst (x K) (S a t) P) := by
    conv_lhs => rw [← at_self (embed K)]
    rw [at_reindex h.low _ hu,inward_zero,inward_one,neg_neg,neg_neg,zpow_one,zpow_ofNat,
      zpow_neg,show 8*(e:ℤ) = (↑(8*e:ℕ):ℤ) by push_cast; rfl,zpow_natCast,near,at_subst,
      at_x,map_add,map_add,at_y,at_C,map_mul,at_C,at_x,map_subst]
    simp only [S,W,map_add,map_mul,map_pow,RingHom.comp_apply]
    rw [add_comm _ (embed K (C a))]
  rw [he,← mul_assoc,← mul_inv,← pow_add,show e+8*e = 9*e by omega]

theorem Piece.degree (h : Piece P e a t) :
    (border (critical e (near a t P))).natDegree = 4*e := by
  have hs := h.start.column_degree (a := 2) (b := 1) (by decide) (by decide)
    (by rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]; exact h.low)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← mul_assoc] at hs
  rw [show (2:ℤ)*4 = 8 by decide] at hs
  exact hs

end J2.Parabolic
