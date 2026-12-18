module

public import J2.Fourteen360.Affine

/-! # The sevenfold edge in the reciprocal chart -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def cross (δ : K) := subst (x K) (y K^2*linear δ)
def shear (K : Type*) [Field K] := subst (x K*y K) (y K)

private theorem lift_monomial (δ a : K) (i j k t : ℕ) (hl : 2*k+j ≤ t) :
    reindex (dir 0 1) (↑t) 0 (C a*(x K^i*(disc δ^k*y K^j))) =
      C a*(x K^(t-(2*k+j))*(y K^i*linear δ^k)) := by
  have hx := bound_x K (dir 0 1)
  have hy := bound_y K (dir 0 1)
  have hd := linear_top δ
  have hr := (hx.pow i).mul ((hd.pow k).mul (hy.pow j))
  have ht : reindex (dir 0 1) (dir 0 1 0) 0 (x K) = y K := by
    simpa [wt_dir,monomial_pair] using reindex_term (dir 0 1) 0 0 (idx 1 0) (1:K)
  have hu : reindex (dir 0 1) (dir 0 1 1) 0 (y K) = 1 := by
    simpa [wt_dir,monomial_pair] using reindex_term (dir 0 1) 1 0 (idx 0 1) (1:K)
  rw [reindex_C_mul,hr.reindex_raise (by simp only [dir_zero,dir_one]; omega),
    (hx.pow i).reindex_mul ((hd.pow k).mul (hy.pow j)),(hd.pow k).reindex_mul (hy.pow j),
    hx.reindex_pow,hy.reindex_pow,hd.reindex_pow,ht,hu,linear_reverse,one_pow,mul_one,
    show ((t:ℤ)-(i*dir 0 1 0+(k*2+j*dir 0 1 1))).toNat = t-(2*k+j) by simp; omega]

theorem Inverted.child_term (h : Inverted n P δ A) {m : Exponent} (hm : m ∈ P.support)
    (a : K) :
    cross δ (reindex (dir 0 1) (↑(18*n:ℕ)) 0
      (reindex (dir 1 0) (↑(9*n:ℕ)) 1 (push δ (invert 1 (2*(8*n)) (MvPolynomial.monomial m a))))) =
      linear δ^(9*n)*shear K (focus 1 2 (14*n) (MvPolynomial.monomial m a)) := by
  have h₁ := h.heavy _ hm
  have h₂ := h.box.degree _ hm
  rw [wt_inward] at h₁
  rw [wt_dir] at h₂
  let i := m 0+m 1-7*n
  let j := m 1
  let k := 16*n-(m 0+m 1)
  let t := 18*n-(2*k+j)
  have hl : 2*k+j ≤ 18*n := by unfold k j; omega
  have ht : (-((↑(1:ℕ):ℤ)*↑(14*n:ℕ))-wt (inward ↑(1:ℕ) ↑(2:ℕ)) m).toNat = t := by
    unfold t k j; rw [wt_inward]; norm_num; omega
  rw [h.monomial hm,lift_monomial _ _ _ _ _ _ hl,cross,shear,focus,reindex_term,ht]
  have hv : subst (x K) (y K^2*linear δ) (linear δ) = linear δ := by simp [linear]
  simp only [map_mul,map_pow,subst_C,subst_x,subst_y,hv]
  change C a*(x K^t*((y K^2*linear δ)^i*linear δ^k)) =
    linear δ^(9*n)*(C a*((x K*y K)^t*y K^j))
  have he : 9*n = i+k := by unfold i k; omega
  have hs : 2*i = t+j := by unfold i t k j; omega
  rw [mul_pow,← pow_mul,hs,pow_add,mul_pow,he,pow_add]
  ring

theorem Inverted.child (h : Inverted n P δ A) :
    cross δ (reciprocal n (output n A)) = linear δ^n*shear K (focus 1 2 (14*n) P) := by
  have hn : linear δ ≠ 0 := by
    intro he
    have hh := congrArg border he
    simp [linear] at hh
  have hh : cross δ (reindex (dir 0 1) (↑(18*n:ℕ)) 0 (disc δ^(8*n)*output n A)) =
      linear δ^(9*n)*shear K (focus 1 2 (14*n) P) := by
    rw [← h.through,P.as_sum]
    simp only [invert,focus,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => h.child_term hm _
  have hd := linear_top δ
  have hr : cross δ (linear δ) = linear δ := by simp [cross,linear]
  rw [show (↑(18*n:ℕ):ℤ) = ↑(8*n:ℕ)*2+↑(2*n:ℕ) by omega,
    (hd.pow (8*n)).reindex_mul h.vertical,hd.reindex_pow,linear_reverse,
    map_mul,map_pow,hr,show 9*n = 8*n+n by omega,pow_add,mul_assoc] at hh
  exact mul_left_cancel₀ (pow_ne_zero (8*n) hn) hh

end J2.Fourteen360
