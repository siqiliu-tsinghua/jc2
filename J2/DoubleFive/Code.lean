module

public import J2.DoubleFive.Bracket
public import J2.Check.Labels

/-! # Sparse coordinate computations for the bracket -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check
open MvPolynomial (C)

variable {K : Type*} [Field K] {a b d : K} {σ : ℕ → K}

theorem outside (a b d : K) (u v t i p : ℕ) (h : v < 2*p ∨ 2*p+t < v) :
    coord a b d u v t i p = 0 := by
  induction t using Nat.strong_induction_on generalizing i p with
  | h t ih =>
    match t with
    | 0 => rw [coord,ite_eq_right (by omega)]
    | 1 => rw [coord,ite_eq_right (by omega)]
    | n+2 =>
      rw [coord,ih n (by omega) _ _ (by omega),ih (n+1) (by omega) _ _ (by omega),
        ih (n+1) (by omega) _ _ (by omega),ih (n+1) (by omega) _ _ (by omega),
        ih n (by omega) _ _ (by omega)]
      ring

namespace Code

def A := label 0
def B := label 1
def D := label 2
def J := label 3

def raw (u v : ℕ) : ℕ → ℕ → ℕ → Check.Sum
  | 0,i,p => if u = i ∧ v = 2*p then [(1,1)] else []
  | 1,i,p => if u = i ∧ v = 2*p+1 then [(1,1)] else []
  | n+2,i,p =>
    add (raw u v n i (p+1))
      (add (raw u v (n+1) i p)
        (add (times (A,1) (raw u v (n+1) (i+1) p))
          (add (times (B,1) (raw u v (n+1) (i+2) p)) (times (D,-1) (raw u v n (i+3) p)))))

def read (u v t i p : ℕ) :=
  if u < i ∨ v < 2*p ∨ 2*p+t < v then [] else raw u v t i p

def yy (u v t i p : ℕ) :=
  add (times (1,2) (read u v (t+1) i p))
    (add (times (1,-1) (read u v t i p))
      (add (times (A,-1) (read u v t (i+1) p)) (times (B,-1) (read u v t (i+2) p))))

def xx (u v t i p : ℕ) :=
  add (times (A,-1) (read u v (t+1) (i+1) p))
    (add (times (B,-2) (read u v (t+1) (i+2) p))
      (times (D,3) (read u v t (i+3) p)))

def side (r : ℤ) (u v i t p l k m : ℕ) :=
  add (times (1,(r-i)*k) (read u v (t+(k-1)) (i+l) (p+m)))
    (add (times (1,(r-i)*m) (yy u v (t+k) (i+l) (p+(m-1))))
      (times (1,(t:ℤ)*m) (xx u v (t-1+k) (i+l) (p+(m-1)))))

structure Values (σ : ℕ → K) (a b d : K) : Prop where
  ha : value σ A = a
  hb : value σ B = b
  hd : value σ D = d

variable (h : Values σ a b d)
include h

theorem Values.raw_ok (u v t i p : ℕ) :
    eval σ (raw u v t i p) = coord a b d u v t i p := by
  induction t using Nat.strong_induction_on generalizing i p with
  | h t ih =>
    match t with
    | 0 => simp only [raw,coord]; split <;> simp [eval,value_one]
    | 1 => simp only [raw,coord]; split <;> simp [eval,value_one]
    | n+2 =>
      rw [raw,coord]
      simp only [eval_add,eval_times,h.ha,h.hb,h.hd,ih n (by omega),ih (n+1) (by omega),
        Int.cast_one,Int.cast_neg]
      ring

theorem Values.read_ok (u v t i p : ℕ) :
    eval σ (read u v t i p) = coord a b d u v t i p := by
  unfold read
  split
  · rename_i hv
    rcases hv with hi|hh
    · exact (past a b d u v t i p hi).symm
    · exact (outside a b d u v t i p hh).symm
  exact h.raw_ok _ _ _ _ _

theorem Values.side_ok (r : ℤ) (u v i t p l k m : ℕ) :
    eval σ (side r u v i t p l k m) = row a b d u v (half a b d r i t p l k m) := by
  rw [half,mul_assoc (C _) (atom _ _ _ _ _ _) (dy _ _),
    mul_assoc (C _) (atom _ _ _ _ _ _) (dx _ _ _)]
  simp only [side,yy,xx,eval_add,eval_times,h.ha,h.hb,h.hd,value_one,h.read_ok,
    Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,Int.cast_one,
    map_add,row_scale,read_dy,read_dx,axisY,axisX]
  rw [atom,row_read]
  ring

end Code

end J2.DoubleFive
