module

public import J2.Seven360.Fourth.Diagonal.Tail
public import J2.Seven360.Fourth.Diagonal.Regular

/-! # From the separated moments to a constant determinant -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


theorem reflect_power (hd : D.natDegree = 2) (m : ℕ) :
    reflect (2*m) (D^m) = (reflect 2 D)^m := by
  induction m with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero,← C_1,reflect_C,pow_zero,mul_one]
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ,
      reflect_mul _ _ (by rw [natDegree_pow,hd,Nat.mul_comm] : (D^m).natDegree ≤ 2*m) hd.le,ih]

def contribution (A B L : K[X]) (j : ℕ) :=
  A^j*B+(A+X^6)^j*L

theorem combined (hd : D.Monic) (hm : D.natDegree = 2)
    (hv : 2*m = n+1) (hk : k ≤ n)
    (h : ∀ j, j < 12+k → read (D^m) (X^j*P) =
      (X^k*contribution A B L j).coeff j) :
    (P %ₘ D^m).natDegree ≤ n-k ∧
    drop 12 (reflect (n-k) (P %ₘ D^m)) =
      drop 12 (reflect 2 D)^m*observe A B L k := by
  have hm' : (D^m).natDegree = n+1 := by rw [natDegree_pow,hm,Nat.mul_comm,hv]
  obtain ⟨hi,he⟩ := tail_entry (hd.pow m) hm' P hk (fun j hj => by
    rw [h j (by omega),coeff_X_pow_mul',ite_eq_right (by omega)]) 12
  refine ⟨hi,?_⟩
  rw [he,← hv,reflect_power hm,map_pow]
  congr 1
  rw [observe,diag,diag,← map_add]
  apply drop_coeff
  intro j hj
  rw [series_at _ hj,h _ (by omega),coeff_X_pow_mul,coeff_add,trace_at _ _ _ hj,trace_at _ _ _ hj]
  simp only [contribution,pow_add,coeff_add]
  ring_nf

end Diagonal

end Fourth

end J2.Seven360
