module

public import J2.ThreeEightyFour.AtlasClear
import J2.Local.Unpad

/-! # The pair of bounded outputs in quotient coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def flip (m : ℤ) (P : Plane K) := reindex (dir 1 1) m 1 P

def source (a b c z w : K) : Plane K :=
  x K^4*y K + C z*x K^5 + C w*x K^4 - C (b*c)*x K^3 + C b*x K^2 -
    C (c/a)*x K - C a⁻¹

theorem flip_bound {d : ℤ} (hp : Bound (dir 1 1) P d) :
    Bound (dir 1 1) (flip d P) d := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := reindex_hit he
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp t ht)),wt_dir]
  omega

theorem flip_flip {d : ℤ} (hp : Bound (dir 1 1) P d) :
    flip d (flip d P) = P := by
  rw [flip,flip,P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [reindex_monomial,reindex_monomial,wt_dir,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hp e he)),wt_dir]
  congr 2
  ext i
  fin_cases i <;> simp
  omega

theorem flip_power (a : K) (j : ℕ) :
    flip 5 (C a*x K^j) = C a*x K^(5-j) := by
  rw [flip,← mul_one (x K^j),← pow_zero (y K),reindex_xy]
  simp

theorem flip_quint (a b c z w : K) : flip 5 (quint a b c z w) = source a b c z w := by
  have hy : flip 5 (y K) = x K^4*y K := by
    simpa [flip,wt_dir,monomial_pair] using reindex_term (dir 1 1) 5 1 (idx 0 1) (1:K)
  have hw := flip_power w 1
  rw [pow_one] at hw
  simp only [source,quint,stem,flip,map_sub,map_add,reindex_C]
  unfold flip at hy hw
  rw [hy,hw]
  have hh := flip_power (K := K)
  unfold flip at hh
  rw [hh,hh,hh,hh]
  norm_num

theorem flip_jac (hp : Bound (dir 1 1) P 16) (hq : Bound (dir 1 1) Q 24)
    (hr : Bound (dir 1 1) R 5) (hj : localJac 16 24 P Q = C J*x K^33*R) :
    jac (flip 16 P) (flip 24 Q) = C J*flip 5 R := by
  have hw : dir 1 1 = inward (-1) (-1) := by funext t; simp [inward]
  have hx : Bound (dir 1 1) (C J*x K^33) 33 := ((tx K).bound.pow 33).C_mul J
  have he : reindex (dir 1 1) 33 1 (C J*x K^33) = C J := by
    rw [← mul_one (x K^33),← pow_zero (y K),reindex_xy]
    norm_num
  unfold flip
  rw [hw] at hp hq hr hx he ⊢
  have ht := reindex_inward hp hq 16 24
  rw [hj,Int.cast_neg,Int.cast_one,neg_one_mul (C J*x K^33*R),map_neg,
    show (16:ℤ)+24+ -1 = 33+(1+5) by decide] at ht
  have hu : reindex (inward (-1) (-1)) (1+5) 1 R =
      x K * reindex (inward (-1) (-1)) 5 1 R := by
    rw [hr.reindex_raise (by decide : (5:ℤ) ≤ 1+5)]
    norm_num
  rw [hx.reindex_mul (hr.mono (by decide : (5:ℤ) ≤ 1+5)),he,hu,
    show (-1:ℤ)*16+16 = 0 by decide,show (-1:ℤ)*24+24 = 0 by decide] at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  unfold jac
  simp only [localJac,radial,Int.cast_zero] at ht
  linear_combination -ht

def moved (a b c z w : K) (m E : ℤ) (P : Plane K) :=
  subst (x K) (quint a b c z w) (recast m E P)

def table (a b c z w : K) (m E : ℤ) (P : Plane K) :=
  flip E (moved a b c z w m E P)

structure Tables (P Q : Plane K) (a b c z w J : K) : Prop where
  left : Bound (dir 1 1) P 16
  right : Bound (dir 1 1) Q 24
  jn : J ≠ 0
  an : a ≠ 0
  bn : b ≠ 0
  equation : jac P Q = C J*source a b c z w

theorem tables [CharZero K] (h : Remaining P Q f a b J)
    (hp : U = subst (x K) (shiftY 1 c) (center a P))
    (hq : V = subst (x K) (shiftY 1 c) (center a Q))
    (hl : Bound (inward 5 4) U (-240)) (hr : Bound (inward 5 4) V (-360)) (z w : K) :
    Tables (table a b c z w 64 16 U) (table a b c z w 96 24 V) a b c z w J := by
  have h₁ : Bound (dir 1 1) (moved a b c z w 64 16 U) 16 :=
    recast_bound (E := 16) h.an z w h.left hp hl
  have h₂ : Bound (dir 1 1) (moved a b c z w 96 24 V) 24 :=
    recast_bound (E := 24) h.an z w h.right hq hr
  refine ⟨flip_bound h₁,flip_bound h₂,h.face.jn,h.an,h.bn,?_⟩
  rw [← flip_quint]
  apply flip_jac h₁ h₂ (quint_top h.an b c z w).bound
  rw [moved,moved,localJac_subst_y,recast_pair h hp hq hl hr,quint_dy,
    map_mul,map_mul,map_pow,subst_x,subst_y,subst_C,mul_one]

end J2.ThreeEightyFour.Atlas
