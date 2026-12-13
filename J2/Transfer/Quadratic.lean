module

public import J2.Transfer.Swap
public import J2.TwoRoots.Degree

/-! # Ordinary degree in a quadratic coordinate from a sharp centered bound -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}

namespace QuadraticChart

def delta (c : K) := y K^2 - C c * x K

theorem delta_bound (c : K) : Bound (dir 2 1) (delta c) 2 :=
  ((bound_y K (dir 2 1)).pow 2).sub ((bound_x K _).C_mul _)

theorem restore (hc : c ≠ 0) (P : Plane K) :
    subst (delta c) (y K) (subst (C c⁻¹*(y K^2-x K)) (y K) P) = P := by
  rw [subst_subst,delta,map_mul,subst_C,map_sub,map_pow,subst_y,subst_x]
  rw [show C c⁻¹*(y K^2-(y K^2-C c*x K)) = x K by
    have h : C c⁻¹*C c = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]
    linear_combination x K*h]
  exact subst_id _

theorem reindex_delta (c : K) :
    reindex (dir 2 1) 2 1 (delta c) = y K^2-C c := by
  rw [delta,map_sub,reindex_C_mul,
    show y K^2 = monomial (idx 0 2) 1 by simp [monomial_pair],
    show x K = monomial (idx 1 0) 1 by simp [monomial_pair],
    reindex_term,reindex_term,wt_dir,wt_dir]
  norm_num [monomial_pair]

def unitRow (z a : K) (d : Exponent) : Polynomial K :=
  Polynomial.C a * (Polynomial.X+2*Polynomial.C z)^d 0 *
    (Polynomial.X+Polynomial.C z)^d 1

theorem at_term (z a : K) (hd : wt (dir 2 1) d ≤ m) :
    center z (reindex (dir 2 1) m 1 (subst (delta (z^2)) (y K) (monomial d a))) =
      x K^(m-2*d 0-d 1)*vertical (Polynomial.X^d 0*unitRow z a d) := by
  have hx : reindex (dir 2 1) 1 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term,wt_dir]
    norm_num [monomial_pair]
  rw [reindex_subst_term (v := dir 2 1) (delta_bound _) (bound_y K _) hd,dir_zero,dir_one,
    reindex_delta,hx,wt_dir,show ((m:ℤ)-(↑(d 0)*2+↑(d 1)*1)).toNat = m-2*d 0-d 1 by omega]
  simp only [center,map_mul,map_pow,map_sub,subst_x,subst_y,subst_C,unitRow,
    map_add,map_ofNat,vertical_C,vertical_X]
  rw [show (y K+C z)^2-C z^2 = y K*(y K+2*C z) by ring,mul_pow]
  ring

theorem detect [CharZero K] (hz : z ≠ 0) (ha : c ≠ 0)
    (hd : wt (dir 2 1) d ≤ m) :
    entry (center z (reindex (dir 2 1) m 1 (subst (delta (z^2)) (y K) (monomial d c))))
      (m-2*d 0-d 1) (d 0) ≠ 0 := by
  rw [at_term _ _ hd,entry_x_vertical,ite_eq_left rfl,
    mul_comm (Polynomial.X^d 0),Polynomial.coeff_mul_X_pow',Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]
  simp [unitRow,hz,ha]

theorem isolate (z : K) (hp : Bound (dir 2 1) P m) (hd : d ∈ P.support)
    (hl : ∀ e ∈ P.support, e 0+e 1 ≤ d 0+d 1) :
    entry (center z (reindex (dir 2 1) m 1 (subst (delta (z^2)) (y K) P)))
      (m-2*d 0-d 1) (d 0) =
    entry (center z (reindex (dir 2 1) m 1
      (subst (delta (z^2)) (y K) (monomial d (P.coeff d))))) (m-2*d 0-d 1) (d 0) := by
  conv_lhs => rw [P.as_sum,map_sum,map_sum,map_sum,entry,coeff_sum]
  apply Finset.sum_eq_single_of_mem d hd
  intro e he hne
  have hi := hp _ hd
  have hj := hp _ he
  have hh := hl e he
  rw [at_term _ _ hj,← entry,entry_x_vertical]
  split
  · rename_i heq
    have hx : d 0 < e 0 := by
      rw [wt_dir] at hi hj
      by_contra! hn
      exact hne (exp_ext (by omega) (by omega))
    exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hx
  rfl

theorem ordinary_of_center [CharZero K] (hz : z ≠ 0) (hp : Bound (dir 2 1) P m)
    (hv : Bound (inward 1 1) (center z (reindex (dir 2 1) m 1
      (subst (delta (z^2)) (y K) P))) (-↑n)) :
    Bound ordinary P ((m:ℤ)-n) := by
  intro e he
  obtain ⟨d,hd,hl⟩ := Finset.exists_max_image P.support (fun d => d 0+d 1) ⟨e,he⟩
  have hi := hp _ hd
  have ht := (isolate z hp hd hl).trans_ne (detect hz (mem_support_iff.mp hd) hi)
  have hh := hv _ (mem_support_iff.mpr ht)
  have h := hl e he
  rw [wt_dir] at hi
  rw [wt_inward,idx_left,idx_right] at hh
  rw [wt_ordinary,degree_pair]
  omega

theorem express [CharZero K] (hz : z ≠ 0) (hp : Bound (dir 2 1) P m)
    (hv : Bound (inward 1 1) (center z (reindex (dir 2 1) m 1 P)) (-↑n)) :
    ∃ H : Plane K, P = subst (delta (z^2)) (y K) H ∧ Bound ordinary H ((m:ℤ)-n) := by
  have he := restore (pow_ne_zero 2 hz) P
  refine ⟨_,he.symm,ordinary_of_center hz (hp.subst (Bound.C_mul ?_ _) (bound_y _ _))
    (by rw [he]; exact hv)⟩
  exact ((bound_y K (dir 2 1)).pow 2).sub (bound_x K _)

end QuadraticChart
end J2
