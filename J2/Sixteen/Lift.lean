module

public import J2.Sixteen.Width
public import J2.Approx.DoubleWidth
public import J2.Fold.Rows
public import J2.Approx.Fold

/-! # Power root approximations on both sides of the fivefold split -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}
    {W : Weight} {A : ℤ}


def precision (n : ℕ) := (24*n+29)/5

namespace Fifth
variable (h : Fifth P Q R H f L J b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem shapeP : border P = X^32*(X+C (-b))^8 := by
  rw [h.first,h.shape,mul_pow,← pow_mul,← pow_mul,map_neg,← sub_eq_add_neg]

theorem lift {γ : ℤ} (hp : Level (dir 1 γ) P 40) (hg : 0 ≤ γ) (hn : 0 < n) :
    ∃ S, border S = X^(4*n+4)*(X+C (-b))^n ∧ Level (dir 1 γ) S (5*n+4) ∧
      Fold.Lower (4*n+4) S ∧ x K^(precision n) ∣ y K^32*P^n-S^8 := by
  have hs := Approx.fold_starts (e := 8) h.shapeP (neg_ne_zero.mpr h.other)
  have hj : localJac 40 60 (center (- -b) P) (center (- -b) Q) = x K^96*MvPolynomial.C J := by
    rw [center,localJac_subst_y,show localJac 40 60 P Q = MvPolynomial.C J*x K^96 from h.equation]
    simp [x,y,mul_comm]
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 40) (F := 60) (c := 4) hs
    (by decide) (by decide) hj (by simpa using h.jn) (by decide : 40 ≤ 40) (by decide +kernel)
  rw [show 5*n+4 = 4*n+4+n by omega]
  apply Approx.fold_bounded (e := 8) hg (by decide) (neg_ne_zero.mpr h.other) hn rfl
    h.shapeP hp h.tie.first path hs hb
  all_goals unfold precision; omega

theorem backward (hr : Reverse P) (hn : 0 < n) (he : 2 ∣ n) :
    ∃ T, MonicY T (5*n) ∧ Level (dir 1 2) T (5*n) ∧
      x K^(5*n+2) ∣ (invert 2 40 P)^n-T^8 := by
  refine Approx.reverse_lift (e := 8) (k := 20) (by decide) hn rfl (by omega) hr.1
    h.table.monic ?_ (fun _ hs => h.toColumn.width hr.1 hs)
  intro t ht
  rw [show border (invert 2 40 P) = faceCol (dir 1 2) (40*dir 1 2 1) P from
    hr.1.border_reindex _] at ht ⊢
  exact h.half (by decide) (by decide) hr.1 hr.2 t ht

theorem gap {S : Plane K} {u : ℕ} (hr : Reverse P) (hn : 0 < n) (he : 2 ∣ n)
    (hs : border S = X^(4*n+4)*(X+C (-b))^n) (hl : Level (dir 1 2) S (5*n+4))
    (hd : x K^(precision n) ∣ y K^32*P^n-S^8)
    (hi : i < precision n) (hu : u < 5*n+2) (hj : j < 4)
    (ht : i+u+j*2 = (5*n+4)*2) : entry S i j = 0 := by
  obtain ⟨T,hm,hT,hv⟩ := h.backward hr hn he
  refine Approx.reverse_gap (e := 8) (by decide) hr.1 hm hT hv
    (Approx.monic_level hl (by decide) ?_ ?_) hl hd hi hu hj ht
  · rw [hs]
    exact (monic_X_pow _).mul ((monic_X_add_C _).pow _)
  rw [hs,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero _))]
  rw [natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  omega

end Fifth

end J2.Sixteen
