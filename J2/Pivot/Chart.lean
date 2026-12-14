module

public import J2.Pivot.Bounds
public import J2.Approx.Power

/-! # Reading the size and source of a rescaled critical group -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial Residue

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {z J : K} {E D E' D' : ℤ} {a b m n k l i j : ℕ}

theorem move_degree (hp : Bound (inward a b) (center z P) (-(m:ℤ))) (ha : 0 < a)
    (hb : 0 < b) (ht : (border P).rootMultiplicity z = k) (hk : 0 < k)
    (he : a*k = m) : (border (move z a b m P)).natDegree = k := by
  have hn : border P ≠ 0 := by intro hz; rw [hz,rootMultiplicity_zero] at ht; omega
  rw [move,hp.border_reindex,← he,Nat.cast_mul]
  exact (row_center_starts hn ht).front_degree ha hb

theorem centered_source (he : localJac E D P Q = MvPolynomial.C J*x K^n) (z : K) :
    localJac E D (center z P) (center z Q) = MvPolynomial.C J*x K^n := by
  rw [center,localJac_subst_y,he]
  simp [y]

theorem move_source (hp : Bound (inward a b) (center z P) (-(m:ℤ)))
    (hq : Bound (inward a b) (center z Q) (-(n:ℤ)))
    (he : localJac E D P Q = MvPolynomial.C J*x K^i)
    (h₁ : (b:ℤ)*E-m = E') (h₂ : (b:ℤ)*D-n = D')
    (h₃ : (-(m:ℤ)+ -(n:ℤ)+a+(b:ℤ)*i).toNat = j) :
    localJac E' D' (move z a b m P) (move z a b n Q) =
      MvPolynomial.C ((b:K)*J)*x K^j := by
  have ht := inward_source hp hq (centered_source he z)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,h₁,h₂,h₃,Int.cast_natCast] at ht
  exact ht

theorem ordinary (he : localJac 0 0 P Q = MvPolynomial.C J*x K^(n+1)) :
    jac P Q = MvPolynomial.C (-J)*x K^n := by
  have hl : localJac 0 0 P Q = -x K*jac P Q := by
    simp only [localJac,radial,Int.cast_zero,jac]
    ring
  rw [hl,pow_succ] at he
  apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0:Fin 2) : x K ≠ 0)
  rw [map_neg]
  linear_combination -he

variable [CharZero K]

theorem base_degree (hd : (border P).natDegree = m) :
    (Point.base P).natDegree = m-1 := by
  rw [Point.base,natDegree_derivative,hd]

theorem base_order (hd : (border P).rootMultiplicity z = k) (hk : 0 < k) :
    (Point.base P).rootMultiplicity z = k-1 := by
  have hn : border P ≠ 0 := by intro hz; rw [hz,rootMultiplicity_zero] at hd; omega
  rw [Point.base,derivative_rootMultiplicity_of_root ((rootMultiplicity_pos hn).mp
    (show 0 < (border P).rootMultiplicity z by omega)),hd]

theorem base_nz (hd : (border P).natDegree = m) (hm : 1 < m) : Point.base P ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < (Point.base P).natDegree by rw [base_degree hd];omega)

theorem base_nz_of_order (hd : (border P).rootMultiplicity z = k) (hk : 1 < k) :
    Point.base P ≠ 0 := by
  have ho := base_order hd (by omega)
  intro he
  rw [he,rootMultiplicity_zero] at ho
  omega

namespace Point

variable [IsAlgClosed K] [IsAlgClosed L]

theorem read (h : Point K L) (hi : 0 < i) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) (center z P) (-(m:ℤ)))
    (hq : Bound (inward a b) (center z Q) (-(n:ℤ)))
    (ht : (border P).rootMultiplicity z = k) (hk : 1 < k)
    (hm : a*k = m) (hn : a+j = n) :
    h.single (i*b) P Q z =
      h.r^(i*j*(k-1))*h.total i (move z a b m P) (move z a b n Q) := by
  have hd := move_degree hp ha hb ht (by omega) hm
  have hv := base_order ht (by omega)
  rw [h.transport hi ha hb hp hq (hm ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < k))
    hn (base_nz_of_order ht hk) (base_nz hd hk) (hv.trans (base_degree hd).symm),hv]

end Point

end J2.Pivot
