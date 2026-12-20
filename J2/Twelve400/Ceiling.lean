module

public import J2.Twelve400.Split
public import J2.Minors.RankOne

/-! # An upper bound for the first nonzero moment from the reverse chart -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open Minors Matrix
variable {M : ℕ → K[X]} {A₀ : ℕ → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem anti_degree (hp : ∀ k < j, M k = 0) :
    (principalDet M (j+1)).natDegree = (j+1)*(M j).natDegree := by
  let D := block M (Fin.val : Fin (j+1) → ℕ) Fin.val
  have ht : (D.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro a b hab
    change M (a.val+(Fin.rev b).val) = 0
    rw [Fin.val_rev]
    apply hp
    change a < b at hab
    omega
  have he : (Equiv.Perm.sign (Fin.revPerm (n := j+1)) : K[X])*principalDet M (j+1) =
      (M j)^(j+1) := by
    rw [principalDet,← Matrix.det_permute',Matrix.det_of_isLowerTriangular (D.submatrix id Fin.revPerm) ht]
    have hc (a : Fin (j+1)) : (D.submatrix id Fin.revPerm) a a = M j := by
      change M (a.val+(Fin.rev a).val) = M j
      rw [Fin.val_rev,show a.val+(j+1-(a.val+1)) = j by omega]
    simp_rw [hc]
    simp
  have hn := congrArg natDegree he
  rw [natDegree_pow] at hn
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := j+1))) with hu|hu <;>
    simpa [hu] using hn

theorem ceiling (h : Data 3 4 20 4 20 6 P Q R f J)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (A₀ j) 60 (j+80) 6)
    (hp : ∀ k < j, forward A₀ 60 k = 0) : (forward A₀ 60 j).natDegree ≤ 21+j := by
  have hs' : Source (invert 6 60 P) (invert 6 80 Q) 300 400 2 :=
    h.table.source h.source (by decide) rfl rfl
  have ho : Moment.Order (invert 6 60 P) (invert 6 80 Q) 300 400 2 := by
    obtain ⟨a,ha⟩ := hs'
    rw [Moment.Order,ha]
    exact dvd_mul_left _ _
  have hr : Moment.Ratio (invert 6 60 P) (invert 6 80 Q) 300 400 2 := by
    simpa only [pow_one,mul_one] using (ho.power 1).as_ratio
  have he := principal_degree (h := j+1) (d := (j+1)*(21+j))
    (N := (j+1)*126+(j+1)*j*6) h.table ht (by decide) (k := 126) rfl hr (by decide)
    (by rw [principal_indices]) (by push_cast; nlinarith)
  rw [anti_degree hp] at he
  exact Nat.le_of_mul_le_mul_left he (by omega)

theorem zero_moment (h : Data 3 4 20 4 20 6 P Q R f J)
    (ht : ∀ j, Residue.Table P (y K^j*Q) (A₀ j) 60 (j+80) 6)
    (hp : ∀ k < j, forward A₀ 60 k = 0)
    (hs : ∀ i ≤ 21+j, (forward A₀ 60 j).coeff i = 0) : forward A₀ 60 j = 0 := by
  ext i
  rw [coeff_zero]
  rcases le_or_gt i (21+j) with hi|hi
  · exact hs i hi
  exact coeff_eq_zero_of_natDegree_lt ((ceiling h ht hp).trans_lt hi)

end J2.Twelve400
