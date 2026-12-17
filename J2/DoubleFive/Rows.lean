module

public import J2.DoubleFive.Cell

/-! # Recovering the exact equations below the unprescribed source terms -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

variable {K : Type*} [Field K] {a b d : K} {σ : ℕ → K}

def skip (u v : ℕ) (p q : Cell) :=
  decide (u < p.i+q.i ∨ v+2 < 2*(p.p+q.p) ∨ 2*(p.p+q.p)+p.t+q.t+1 < v)

theorem skip_side (r : ℤ) (u v : ℕ) (p q : Cell) (h : skip u v p q) :
    side r u v p.i p.t p.p q.i q.t q.p = [] := by
  simp only [skip,decide_eq_true_eq] at h
  have ht (t i n : ℕ) (hi : p.i+q.i ≤ i) (hl : p.p+q.p ≤ n+1) (he : n ≤ p.p+q.p)
      (hn : t ≤ p.t+q.t+1) : read u v t i n = [] := by
    rw [read,ite_eq_left (by omega)]
  rw [side,yy,xx]
  simp (disch := omega) only [ht]
  simp [times,add]

def contribution (u v : ℕ) (p q : Cell) :=
  if skip u v p q then [] else
  let k := p.key*q.key
  let s := p.sign*q.sign
  add (times (k,s) (side 20 u v p.i p.t p.p q.i q.t q.p))
      (times (k,-s) (side 24 u v q.i q.t q.p p.i p.t p.p))

def stripe (u v : ℕ) (p : Cell) : List Cell → Check.Sum
  | [] => []
  | q::l => add (contribution u v p q) (stripe u v p l)

def rows (u v : ℕ) (l : List Cell) : List Cell → Check.Sum
  | [] => []
  | p::r => add (stripe u v p l) (rows u v l r)

def equation (u v : ℕ) :=
  add (rows u v (table 6) (table 5)) (times (J,-1) (read u v 2 30 0))

theorem Values.contribution_ok (h : Values σ a b d) (u v : ℕ) (p q : Cell) :
    eval σ (contribution u v p q) =
      row a b d u v (localJac 20 24 (p.run σ a b d) (q.run σ a b d)) := by
  have he : contribution u v p q =
      add (times (p.key*q.key,p.sign*q.sign) (side 20 u v p.i p.t p.p q.i q.t q.p))
          (times (p.key*q.key,-(p.sign*q.sign)) (side 24 u v q.i q.t q.p p.i p.t p.p)) := by
    unfold contribution
    split
    · rename_i hh
      have hv : skip u v q p := by simp only [skip,decide_eq_true_eq] at hh ⊢; omega
      rw [skip_side _ _ _ _ _ hh,skip_side _ _ _ _ _ hv]
      simp [times,add]
    · rfl
  rw [he,eval_add,eval_times,eval_times,value_mul,h.side_ok,h.side_ok,Cell.run,Cell.run,
    localJac_scale,bracket_atom,row_scale,map_sub]
  push_cast
  ring

theorem Values.stripe_ok (h : Values σ a b d) (u v : ℕ) (p : Cell) (l : List Cell) :
    eval σ (stripe u v p l) = row a b d u v
      (localJac 20 24 (p.run σ a b d) (plane σ a b d l)) := by
  induction l with
  | nil => simp [stripe,plane,eval,localJac,radial]
  | cons q l ih =>
    have hh (P Q R : Plane K) :
        localJac 20 24 P (Q+R) = localJac 20 24 P Q + localJac 20 24 P R := by
      simp only [localJac,radial,map_add]; ring
    rw [stripe,eval_add,h.contribution_ok,ih,show plane σ a b d (q::l) =
      q.run σ a b d + plane σ a b d l by simp [plane],hh,map_add]

theorem Values.rows_ok (h : Values σ a b d) (u v : ℕ) (l r : List Cell) :
    eval σ (rows u v l r) = row a b d u v
      (localJac 20 24 (plane σ a b d r) (plane σ a b d l)) := by
  induction r with
  | nil => simp [rows,plane,eval,localJac,radial]
  | cons p r ih =>
    have hh (P Q R : Plane K) :
        localJac 20 24 (P+Q) R = localJac 20 24 P R + localJac 20 24 Q R := by
      simp only [localJac,radial,map_add]; ring
    rw [rows,eval_add,h.stripe_ok,ih,show plane σ a b d (p::r) =
      p.run σ a b d + plane σ a b d r by simp [plane],hh,map_add]

theorem Values.equation_ok (h : Values σ a b d)
    (hs : Source (plane σ a b d (table 5)) (plane σ a b d (table 6)) (value σ J))
    (u v : ℕ) (hu : u ≤ 32) : eval σ (equation u v) = 0 := by
  rw [equation,eval_add,eval_times,h.rows_ok,h.read_ok,hs.read a b d u v hu]
  push_cast
  ring

end Code

end J2.DoubleFive
