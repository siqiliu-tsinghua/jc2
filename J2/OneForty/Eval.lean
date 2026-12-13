module

public import J2.OneForty.Shift

/-! # Evaluating the double cover at the 11/5 cut -/

@[expose] public section
noncomputable section
namespace J2.OneForty
open MvPolynomial TwoRoots Cover

variable {K : Type*} [Field K] {P : Plane K} {e : ℕ} {a b t : K}

def U (a b : K) : Plane K := C a + x K^10 * (C b + x K*y K)
def S (a t b : K) := U a b+C t*x K^5
def β (a b : K) := -(a^2)⁻¹*(2*a*b)
def V (a b : K) : Plane K := -C (a^2)⁻¹*(2*C a*y K+x K^9*(C b+x K*y K)^2)
def offset (a b : K) := y K + C (β a b) + C (a^2)⁻¹*x K^2
def change (a t b : K) := subst (x K+C t) (offset a b)
def result (a t b : K) (e : ℕ) (P : Plane K) := change a t b (back 2 (e*7) P)
def critical (e : ℕ) (P : Plane K) := reindex (inward 11 5) (-(11*(↑(e*3:ℕ):ℤ))) 1 P

theorem quadratic (ha : a ≠ 0) (b : K) :
    x K^11 * V a b + C (β a b)*x K^10 + C (a^2)⁻¹ * U a b^2 = 1 := by
  have hi : C (a^2)⁻¹*C a^2 = (1:Plane K) := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one]
  simp only [V,β,U,map_mul,map_neg,map_ofNat]
  linear_combination hi

theorem Piece.back_eval (h : Piece P e a t b) (ha : a ≠ 0) :
    readAt (dir 5 (-1)) (result a t b e P) (U a b) (V a b) =
      ((embed K (x K)^5)^(e*7))⁻¹*embed K (subst (x K^5) (S a t b) P) := by
  have hn : S a t b ≠ 0 := by
    intro he
    have hh := congrArg border he
    simp [S,U,ha] at hh
  have hu := sx_ne K
  have hs := (map_ne_zero_iff _ (inj K)).mpr hn
  rw [readAt,dir_zero,dir_one,zpow_neg,zpow_ofNat,neg_neg,zpow_one,
    result,change,at_subst,map_add,at_x,at_C,offset,map_add,map_add,at_y,at_C,map_mul,
    at_C,map_pow,at_x,map_subst,map_pow]
  have h₁ : (embed K (x K)^5)⁻¹ * embed K (U a b)+base K t =
      embed K (S a t b)/embed K (x K)^5 := by
    simp only [S,map_add,map_mul,map_pow,base,RingHom.comp_apply]
    field_simp
  have h₂ : embed K (x K)*embed K (V a b)+base K (β a b)+
      base K (a^2)⁻¹*((embed K (x K)^5)⁻¹ * embed K (U a b))^2 =
      ((embed K (x K)^5)^2)⁻¹ := by
    have hv := congrArg (embed K) (quadratic ha b)
    simp only [map_add,map_mul,map_pow,map_one] at hv
    simp only [base,RingHom.comp_apply]
    field_simp
    simp only [one_div]
    linear_combination hv
  rw [h₁,h₂,h.cyclic.back_at _ (pow_ne_zero _ hu) hs]

theorem Piece.pole (h : Piece P e a t b) (ha : a ≠ 0) :
    readAt (dir 5 (-1)) (result a t b e P) (U a b) (V a b) =
      embed K (x K)^(-(↑(2*e:ℕ):ℤ))*embed K (critical e (near a t b P)) := by
  have hu := sx_ne K
  rw [h.back_eval ha,critical]
  have he : embed K (reindex (inward 11 5) (-(11*(↑(e*3:ℕ):ℤ))) 1 (near a t b P)) =
      (embed K (x K)^(11*(e*3)))⁻¹*embed K (subst (x K^5) (S a t b) P) := by
    conv_lhs => rw [← at_self (embed K)]
    rw [at_reindex h.low _ hu,inward_zero,inward_one,neg_neg,neg_neg,zpow_ofNat,zpow_ofNat,
      zpow_neg,show 11*(↑(e*3:ℕ):ℤ) = (↑(11*(e*3):ℕ):ℤ) by push_cast; rfl,zpow_natCast,
      near,at_subst,map_subst]
    simp only [S,U,map_add,map_mul,map_pow,at_x,at_y,at_C,RingHom.comp_apply]
    congr 2
    ring_nf
  rw [he,zpow_neg,zpow_natCast,← mul_assoc,← mul_inv,← pow_add,← pow_mul,
    show 2*e+11*(e*3) = 5*(e*7) by omega]

theorem Piece.degree (h : Piece P e a t b) :
    (border (critical e (near a t b P))).natDegree = e*3 :=
  h.start.column_degree (a := 11) (b := 5) (by decide) (by decide) h.low

end J2.OneForty
