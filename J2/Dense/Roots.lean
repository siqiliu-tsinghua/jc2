module

public import J2.Dense.View

/-! # Degrees and derivatives of packed polynomials -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial

variable {K : Type*} [Field K] {m w d : ℕ}

/-- Interpret a packed coefficient word as a univariate polynomial. -/
def poly (K : Type*) [Field K] : ℕ → ℕ → K[X]
  | 0,w => C (w:K)
  | m+1,w =>
    if w < 64 then C (w:K) else C (↑(w%64:ℕ):K) + X*poly K m (w/64)

theorem eval_poly (x : K) (m w : ℕ) : (poly K m w).eval x = value x m w := by
  induction m generalizing w with
  | zero => rw [poly,eval_C,value]
  | succ m ih =>
    rw [poly,value]
    split
    · exact eval_C
    rw [eval_add,eval_C,eval_mul,eval_X,ih]

theorem degree_poly (K : Type*) [Field K] (hd : d ≤ m) (hw : w/64^d = 1) :
    poly K m w ≠ 0 ∧ (poly K m w).natDegree = d := by
  induction d generalizing m w with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hw
    subst w
    cases m <;> simp [poly]
  | succ d ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hh : 64 ≤ w := by
      apply (show 64 ≤ 64^(d+1) by rw [pow_succ']; exact Nat.le_mul_of_pos_right _ (by positivity)).trans
      by_contra! ht
      rw [Nat.div_eq_of_lt ht] at hw
      contradiction
    obtain ⟨hn,hg⟩ := ih (m := m) (w := w/64) (by omega)
      (by rw [Nat.div_div_eq_div_mul,← pow_succ']; exact hw)
    have he : (poly K (m+1) w).natDegree = d+1 := by
      rw [poly,ite_eq_right (not_lt.mpr hh),natDegree_add_eq_right_of_natDegree_lt,
        natDegree_X_mul hn,hg]
      rw [natDegree_C,natDegree_X_mul hn]
      omega
    exact ⟨ne_zero_of_natDegree_gt (by rw [he]; omega : 0 < (poly K (m+1) w).natDegree),he⟩

/-- An arithmetic circuit for the polynomial and its formal derivative. -/
def jet : ℕ → ℕ → Term × Term
  | 0,w => (.int w,0)
  | m+1,w =>
    if w < 64 then (.int w,0) else
    let t := jet m (w/64)
    (.int (w%64:ℕ)+Term.lit 64*t.1,t.1+Term.lit 64*t.2)

theorem eval_jet (E : Term.Env K) (m w : ℕ) :
    Term.eval E (jet m w).1 = (poly K m w).eval E.x ∧
    Term.eval E (jet m w).2 = (derivative (poly K m w)).eval E.x := by
  have h (w : ℕ) : Term.eval E (.int w) = w ∧ Term.eval E 0 = 0 := by
    rw [Term.eval_int,Int.cast_natCast,Term.eval_ofNat,Nat.cast_zero]
    exact ⟨rfl,rfl⟩
  induction m generalizing w with
  | zero => simpa [poly,jet] using h w
  | succ m ih =>
    rw [jet,poly]
    split
    · simpa using h w
    simp only [Term.eval_add,Term.eval_mul,Term.eval_param,(h _).1,(ih _).1,(ih _).2,
      derivative_add,derivative_C,zero_add,derivative_mul,derivative_X,one_mul,
      eval_add,eval_mul,eval_X,eval_C,and_self]

theorem map_value {L : Type*} [Field L] (φ : K →+* L) (x : K) (m w : ℕ) :
    φ (value x m w) = value (φ x) m w := by
  induction m generalizing w with
  | zero => rw [value,value,map_natCast]
  | succ m ih =>
    rw [value,value]
    split
    · exact map_natCast _ _
    rw [map_add,map_mul,map_natCast,ih]

end J2.Dense
