module

public import J2.DoubleFive.Setup

/-! # Encoding a pair of expansions by a common valuation -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

variable {K : Type*} [Field K] {a b d j : K} {p q : ℕ × ℕ → K}

def coords (p q : ℕ × ℕ → K) (a b d j : K) (n : ℕ) :=
  if n = 0 then a else if n = 1 then b else if n = 2 then d else if n = 3 then j
  else if n = 4 then p (15,2) + d*p (12,3) - p (15,1)
  else (if n < 341 then p else q) ((n-16)%325/13,(n-16)%13)

def assigned (p q : ℕ × ℕ → K) (a b d j : K) := fun i => coords p q a b d j (decode i)

def Light (σ : ℕ → K) :=
  value σ (label 4) = value σ (tag 5 15 2) + value σ D * value σ (tag 5 12 3) -
    value σ (tag 5 15 1)

structure Exact (σ : ℕ → K) : Prop where
  equations : ∀ u v, u ≤ 32 → eval σ (equation u v) = 0
  jn : value σ J ≠ 0
  light : Light σ

variable (p q a b d j)

theorem read_label {i : ℕ} (h : i < 1536) :
    value (assigned p q a b d j) (label i) = coords p q a b d j i :=
  value_wide _ h

theorem read_tag {i n : ℕ} (hi : 0 < i) (ht : i ≤ 24) (hn : n ≤ 12)
    {e : ℕ} (he : e = 5 ∨ e = 6) :
    value (assigned p q a b d j) (tag e i n) = (if e = 5 then p else q) (i,n) := by
  rw [tag,ite_eq_right hi.ne',read_label _ _ _ _ _ _ (by omega),coords]
  rcases he with rfl|rfl
  all_goals
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
    congr 2 <;> omega

variable {p q a b d j}

theorem exact_of (h : Realized p q a b d j) : Exact (assigned p q a b d j) := by
  let σ := assigned p q a b d j
  have hv : Values σ a b d := by
    constructor <;> simp (disch := decide) only [σ,A,B,D,read_label] <;> rfl
  have hj : value σ J = j := read_label a b d j p q (i := 3) (by decide)
  refine ⟨fun u v hu => hv.equation_ok ?_ u v hu,by rw [hj]; exact h.jn,?_⟩
  · rw [hv.table_ok p,hv.table_ok q,hj]
    · exact h.source
    · intro i n hs
      unfold Slot at hs
      by_cases hi : i = 0
      · subst i
        rw [show n = 12 by omega,tag,ite_eq_left rfl,value_one,h.second]
      exact read_tag a b d j p q (i := i) (n := n) (by omega) (by omega) (by omega) (.inr rfl)
    · intro i n hs
      unfold Slot at hs
      by_cases hi : i = 0
      · subst i
        rw [show n = 10 by omega,tag,ite_eq_left rfl,value_one,h.first]
      exact read_tag a b d j p q (i := i) (n := n) (by omega) (by omega) (by omega) (.inl rfl)
  · unfold Light
    simp (disch := decide) only [D,read_tag,read_label]
    rfl

end Code

end J2.DoubleFive
