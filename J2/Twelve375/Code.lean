module

public import J2.Twelve375.Expand

/-! # Labeling the two finite tables and reading the original integer equations -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

open Check
variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d p q r : K} {σ : ℕ → K}

def inside (k i j : ℕ) := decide (i+j ≤ 3*k ∧ i+2*j ≤ 4*k ∧ 4*k ≤ 3*i+2*j)

def slot (k i j : ℕ) := (if k = 3 then 16 else 176)+16*i+j
def tag (k i j : ℕ) := label (slot k i j)
def grid (k : ℕ) : Check.Table := fun i j => if inside k i j then (tag k i j,1) else (1,0)

def atSlot (P Q : Plane K) (t : Jet K) (J d q r : K) (i : ℕ) : K :=
  if i < 7 then t.coef i else
  if i = 7 then J else
  if i = 8 then d else
  if i = 9 then q else
  if i = 10 then r else
  if i < 176 then entry P ((i-16)/16) (i%16) else entry Q ((i-176)/16) (i%16)

def assign (P Q : Plane K) (t : Jet K) (J d q r : K) (n : ℕ) : K :=
  atSlot P Q t J d q r (decode n)

theorem Sheet.allowed (h : Sheet P k p) (he : entry P i j ≠ 0) : inside k i j = true := by
  have hm := mem_support_iff.mpr he
  have ht := h.total _ hm
  have hh := h.high _ hm
  have hl := h.low _ hm
  rw [wt_ordinary,degree_pair,idx_left,idx_right] at ht
  rw [wt_dir,idx_left,idx_right] at hh
  rw [wt_inward,idx_left,idx_right] at hl
  simp only [inside,decide_eq_true_eq]
  omega

theorem coordinate (h : inside k i j = true) (hk : k = 3 ∨ k = 5) :
    value (assign P Q t J d q r) (tag k i j) = entry (if k = 3 then P else Q) i j := by
  simp only [inside,decide_eq_true_eq] at h
  unfold assign
  rw [tag,value_label _ (by unfold slot; split <;> omega)]
  rcases hk with rfl|rfl
  · simp only [atSlot,slot,ite_true]
    split_ifs <;> try omega
    congr 1 <;> omega
  simp only [atSlot,slot,show (5:ℕ) ≠ 3 by decide,ite_false]
  split_ifs <;> try omega
  congr 1 <;> omega

theorem encode (h : Sheet P k p) (hh : ∀ i j, inside k i j = true →
    value σ (tag k i j) = entry P i j) :
    Represents σ (grid k) P := by
  intro i j
  rw [grid]
  split
  · rename_i he
    simp [hh i j he]
  rename_i he
  simp [not_ne_iff.mp (mt h.allowed he)]

def equation (i j : ℕ) : Check.Sum :=
  add (expand [] 1 (localRow 9 15 (grid 3) (grid 5) i j))
    (times (1,-1) (expand [] 1 (sourceRow i j)))

def Rows (σ : ℕ → K) := ∀ i j, Check.eval σ (equation i j) = 0

theorem Scene.rows (h : Scene P Q t d J) (q r : K) : Rows (assign P Q t J d q r) := by
  let σ := assign P Q t J d q r
  have ht : ∀ i < 7, value σ (label i) = t.coef i := by
    intro i hi
    unfold σ assign
    rw [value_label _ (by omega)]
    simp [atSlot,hi]
  have hj : value σ (label 7) = J := by
    unfold σ assign
    rw [value_label _ (by decide)]; rfl
  have hd : value σ (label 8) = d := by
    unfold σ assign
    rw [value_label _ (by decide)]; rfl
  have hp : Represents σ (grid 3) P :=
    encode h.left fun _ _ hi => coordinate (P := P) (Q := Q) hi (.inl rfl)
  have hq : Represents σ (grid 5) Q :=
    encode h.right fun _ _ hi => coordinate (P := P) (Q := Q) hi (.inr rfl)
  intro i j
  change Check.eval σ (equation i j) = 0
  rw [equation,Check.eval_add,eval_times,value_one,(start σ).expand,(start σ).expand,
    local_row hp hq,read_source ht hj hd,h.eqn]
  simp

end J2.Twelve375
