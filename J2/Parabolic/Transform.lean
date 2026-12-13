module

public import J2.Parabolic.Input
public import J2.Quartic.Plane

/-! # Unramifying the column and completing the square -/

@[expose] public section
noncomputable section
namespace J2.Parabolic
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a t J : K}

def lower (e : ℕ) (P : Plane K) := deflateY 2 (turn (↑(9*e:ℕ)) P)
def back (e : ℕ) (P : Plane K) := reindex (dir 1 2) (↑(9*e:ℕ)) 1 (lower e P)
def parabola (a : K) : Plane K := y K+C (a^2)⁻¹*x K^2
def change (a t : K) := subst (x K+C t) (parabola a)
def transformed (a t : K) (e : ℕ) (P : Plane K) := change a t (back e P)

namespace Piece

theorem lower_bound (h : Piece P e a t) : Bound (dir 1 2) (lower e P) (↑(9*e:ℕ)) := by
  have ht : Bound (dir 1 1) (turn (↑(9*e:ℕ)) P) (↑(9*e:ℕ)) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := turn_hit hm
    have hu := h.bound _ hd
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hu),
      wt_ordinary,degree_pair]
    omega
  have hv := deflate_level (v := 2) ht (fun _ hd => h.parity.turn h.bound hd)
  rw [mul_one,Nat.cast_ofNat] at hv
  exact hv

theorem back_bound (h : Piece P e a t) : Bound (dir 1 2) (back e P) (↑(9*e:ℕ)) := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := reindex_hit hm
  have hu := h.lower_bound _ hd
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hu),wt_dir]
  omega

theorem transformed_bound (h : Piece P e a t) :
    Bound (dir 1 2) (transformed a t e P) (↑(9*e:ℕ)) :=
  h.back_bound.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide)))
    ((bound_y _ _).add ((((bound_x _ _).pow 2).C_mul _).mono (by decide)))

theorem next (h : Piece P 2 a t) : (coeffX (transformed a t 2 P) 1).natDegree ≤ 8 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeffX_coeff]
  by_contra hne
  have hi := h.transformed_bound _ (mem_support_iff.mpr hne)
  rw [wt_dir,idx_left,idx_right] at hi
  omega

end Piece

theorem lower_jac [CharZero K] (hp : Piece P 2 a t) (hq : Piece Q 3 a t)
    (he : localJac 18 27 P Q = C J*x K^38) :
    localJac 18 27 (lower 2 P) (lower 3 Q) = C (-J/(2:ℕ))*(x K^38*y K^2) := by
  have hh := turn_source_pow (m := 5) hp.bound hq.bound he (by decide)
  exact source_deflate (v := 2) (j := 2) (by decide) (fun _ hd => hp.parity.turn hp.bound hd)
    (fun _ hd => hq.parity.turn hq.bound hd) hh

theorem undo (hp : Bound (dir 1 2) P 18) (hq : Bound (dir 1 2) Q 27)
    (he : localJac 18 27 P Q = C J*(x K^38*y K^2)) :
    jac (reindex (dir 1 2) 18 1 P) (reindex (dir 1 2) 27 1 Q) = C J*y K^2 := by
  have hw : dir 1 2 = inward (-2) (-1) := by funext i; simp [inward]
  rw [hw] at hp hq ⊢
  have ht := reindex_inward hp hq 18 27
  rw [he,show ((-1:ℤ):Plane K)*(C J*(x K^38*y K^2)) = monomial (idx 38 2) (-J) by
    rw [monomial_pair,idx_left,idx_right,Int.cast_neg,Int.cast_one,map_neg]; ring,
    reindex_term,wt_inward,idx_left,idx_right,
    show (18+27+(-2)- -(-1*↑(38:ℕ)+(-2)*↑(2:ℕ)):ℤ).toNat = 1 by decide,
    pow_one,map_neg,show (-1:ℤ)*18+18 = 0 by decide,show (-1:ℤ)*27+27 = 0 by decide] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  simp only [jac,localJac,radial,Int.cast_zero] at ht ⊢
  linear_combination -ht

theorem source [CharZero K] (hp : Piece P 2 a t) (hq : Piece Q 3 a t)
    (ha : a ≠ 0) (hj : J ≠ 0) (he : localJac 18 27 P Q = C J*x K^38) :
    ∃ j : K, ∃ L : Polynomial K, j ≠ 0 ∧ L.natDegree = 1 ∧
      jac (transformed a t 2 P) (transformed a t 3 Q) = C j*(x K^2-vertical L)^2 := by
  have hh := undo hp.lower_bound hq.lower_bound (lower_jac hp hq he)
  change jac (back 2 P) (back 3 Q) = _ at hh
  have hn := pow_ne_zero 2 ha
  refine ⟨-J/(2:ℕ)*((a^2)⁻¹)^2,-Polynomial.C (a^2)*Polynomial.X,
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hj) (by norm_num)) (pow_ne_zero 2 (inv_ne_zero hn)),
    ?_,?_⟩
  · rw [neg_mul,Polynomial.natDegree_neg,Polynomial.natDegree_C_mul hn,Polynomial.natDegree_X]
  · have hc : jac (x K+C t) (parabola a) = 1 := by
      simp [jac,parabola,x,y]
    rw [transformed,transformed,change,jac_subst,hc,mul_one,hh,map_mul,map_pow,
      subst_C,subst_y,map_mul,map_pow,parabola,map_mul,map_neg,vertical_C,vertical_X]
    have h₁ : C (a^2)⁻¹*C (a^2) = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
    have h₂ : y K+C (a^2)⁻¹*x K^2 = C (a^2)⁻¹*(x K^2- -C (a^2)*y K) := by
      linear_combination -y K*h₁
    rw [h₂,mul_pow]
    ring

end J2.Parabolic
