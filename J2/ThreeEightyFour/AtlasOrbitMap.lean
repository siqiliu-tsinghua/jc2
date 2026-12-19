module

public import J2.ThreeEightyFour.AtlasRim

/-! # Passage from the ramified disk to its fourfold quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def onDisk (P : Plane K) := subst (x K*y K) (y K^4) P

theorem disk_recast {E k : ℕ} (ht : Bound (dir 1 1) P m)
    (hl : Bound (inward 5 4) P (-((5:ℤ)*k))) (he : E+5*k = 4*m) :
    onDisk (recast m E P) = y K^E*focus 5 4 k P := by
  rw [onDisk,recast,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t h
  have hh := ht _ h
  have hu := hl _ h
  rw [wt_dir] at hh
  rw [wt_inward] at hu
  rw [reindex_monomial,reindex_term,reindex_term,wt_dir,wt_dir,wt_inward,
    idx_left,idx_right,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,← pow_mul,mul_assoc,← pow_add]
  have eq : ((E:ℤ) - (((m:ℤ) - (↑(t 0) * 1 + ↑(t 1) * 1)).toNat * (4:ℤ) +
      ↑(t 1) * -1)).toNat = (-((5:ℤ)*k) - -(4*t 0 + 5*t 1)).toNat := by omega
  rw [eq,show (-((5:ℤ)*k) - -(4*t 0 + 5*t 1)).toNat +
        4*((m:ℤ) - (↑(t 0) * 1 + ↑(t 1) * 1)).toNat = E+t 1 by omega,pow_add]
  ring

theorem disk_border (P : Plane K) :
    border (onDisk P) = Polynomial.expand K 4 (border P) := by
  rw [onDisk,P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [monomial_pair]
  simp

theorem disk_root (hd : onDisk P = y K^(8*r)*Q)
    (hb : border (C a*Q) = f^r) (ho : Orbits f L 4 0) :
    Polynomial.C a*border P = (Polynomial.X^2*L)^r := by
  apply Polynomial.expand_injective (R := K) (by decide : 0 < 4)
  rw [map_mul,Polynomial.expand_C,← disk_border,hd,map_mul,map_pow,border_y,
    map_pow,map_mul,map_pow,Polynomial.expand_X,mul_pow,← pow_mul,← pow_mul]
  rw [map_mul,border_C,ho.split,pow_zero,one_mul] at hb
  rw [← hb]
  ring

end J2.ThreeEightyFour.Atlas
