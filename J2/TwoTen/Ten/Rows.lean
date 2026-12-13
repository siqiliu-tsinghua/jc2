module

public import J2.TwoTen.Ten.Grid

/-! # The bracket and both boundaries as rows of one coefficient system -/

@[expose] public section
namespace J2.TwoTen.Ten
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {e δ c a m J : K}
  {σ : ℕ → K} {i j : ℕ}

abbrev Item := ℕ × ℤ × ℕ × ℕ

def sourceList (h t v q b : ℕ) : List Item := [
    (1,-1,0,3),
    (h,-1,1,3),
    (b,-2,1,2),
    (b*h,-2,2,2),
    (q,-2,2,2),
    (q*h,-2,3,2),
    (v,-2,3,2),
    (v*h,-2,4,2),
    (t*h^2,-1,3,2),
    (b*b,-1,2,1),
    (b*b*h,-1,3,1),
    (b*q,-2,3,1),
    (b*q*h,-2,4,1),
    (b*v,-2,4,1),
    (b*v*h,-2,5,1),
    (b*t*h^2,-1,4,1),
    (q*q,-1,4,1),
    (q*q*h,-1,5,1),
    (q*v,-2,5,1),
    (q*v*h,-2,6,1),
    (q*t*h^2,-1,5,1),
    (v*v,-1,6,1),
    (v*v*h,-1,7,1),
    (v*t*h^2,-1,6,1)]

def select (jc i j : ℕ) : List Item → Row
  | [] => []
  | (u,z,r,l)::s => if r = i ∧ l = j then (jc,u,z)::select jc i j s else select jc i j s

noncomputable def poly (σ : ℕ → K) (jc : ℕ) : List Item → Plane K
  | [] => 0
  | (u,z,r,l)::s => C ((z:K)*value σ jc*value σ u)*(x K^r*y K^l) + poly σ jc s

theorem select_read (σ : ℕ → K) (jc i j : ℕ) (l : List Item) :
    rowValue σ (select jc i j l) = entry (poly σ jc l) i j := by
  induction l with
  | nil => simp [select,poly,rowValue,entry]
  | cons t s ih =>
    obtain ⟨u,z,r,l⟩ := t
    rw [select,poly,entry_add,entry_monomial,← ih]
    split <;> simp [rowValue]

set_option maxHeartbeats 3200000 in
theorem poly_eval (σ : ℕ → K) (jc h t v q b : ℕ) :
    poly σ jc (sourceList h t v q b) =
      -(y K*target (value σ jc) (value σ h) (value σ t) (value σ v) (value σ q) (value σ b)) := by
  simp only [sourceList,poly,value_mul,value_pow,value_one]
  simp only [target,path,map_mul,map_neg,map_pow,map_one,Int.cast_ofNat,
    Int.cast_neg,map_ofNat,Int.cast_one]
  ring

def bracketRows : System := fun i j =>
  localRow 3 5 (grid 3) (grid 5) i j ++
    select jacCode i j (sourceList scaleCode delta gamma alpha beta)

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]

theorem Reduced.bracket (g : Reduced P Q J e δ c a m) :
    Solution (inputs P Q J e δ c a m) bracketRows := by
  intro i j
  rw [bracketRows,row_append,local_row g.grids.1 g.grids.2,g.eqn,select_read,poly_eval,read_jacCode,
    read_scaleCode,read_gamma,read_delta,read_alpha,read_beta,← entry_add,add_neg_cancel]
  simp [entry]

def dual (s : ℕ) : Check.Table := fun i j =>
  if i ≤ 2*s ∧ j ≤ s then grid s (s-j) (2*s-i) else (0,0)

theorem Rect.dual (h : Rect s P) (hp : Represents σ (grid s) P) :
    Represents σ (Ten.dual s) (turnW s P) := by
  intro i j
  rw [Ten.dual,h.entry_turn]
  split
  · exact hp _ _
  simp

theorem Rect.ord (h : Rect s P) : Bound ordinary P ↑(3*s) := by
  intro d hd
  have h₁ := h.width _ hd
  have h₂ := h.height _ hd
  rw [wt_axis] at h₁ h₂
  rw [wt_ordinary,degree_pair]
  omega

theorem Rect.turn_ord (h : Rect s P) : Bound ordinary (turnW s P) ↑(3*s) := by
  intro d hd
  have hh : entry (turnW s P) (d 0) (d 1) ≠ 0 := by
    rw [entry,idx_eta]
    exact mem_support_iff.mp hd
  rw [h.entry_turn] at hh
  rw [wt_ordinary,degree_pair]
  split at hh
  · omega
  exact (hh rfl).elim

def lowRow (s i j : ℕ) := shearRow (3*s) (grid s) beta alpha 1 2 i j
def highRow (s i j : ℕ) := shearRow (3*s) (dual s) scaleCode delta 0 1 i j

theorem Form.regular (h : Form s e δ a m P) (hp : Represents σ (grid s) P)
    (hm : value σ beta = m) (ha : value σ alpha = a) (hi : i+3*j < s) :
    rowValue σ (lowRow s i j) = 0 := by
  rw [lowRow,shear_row hp h.rect.ord,hm,ha,pow_one]
  by_contra hn
  have ht := h.low _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Form.infinite (h : Form s e δ a m P) (hp : Represents σ (grid s) P)
    (he : value σ scaleCode = e) (hd : value σ delta = δ) (hi : j < 2*i) (hi' : i ≤ s) :
    rowValue σ (highRow s j (s-i)) = 0 := by
  rw [highRow,shear_row (h.rect.dual hp) h.rect.turn_ord,he,hd,pow_zero,pow_one,mul_one]
  by_contra hn
  have ht := h.high _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

def system : System := fun i j =>
  if 20 ≤ j ∧ i+3*(j-20) < 3 then lowRow 3 i (j-20)
  else if 40 ≤ j ∧ i+3*(j-40) < 5 then lowRow 5 i (j-40)
  else if 60 ≤ j ∧ j-60 < 2*i ∧ i ≤ 3 then highRow 3 (j-60) (3-i)
  else if 80 ≤ j ∧ j-80 < 2*i ∧ i ≤ 5 then highRow 5 (j-80) (5-i)
  else bracketRows i j

theorem Reduced.solution (g : Reduced P Q J e δ c a m) :
    Solution (inputs P Q J e δ c a m) system := by
  intro i j
  unfold system
  split
  · exact g.left.regular g.grids.1 (read_beta ..) (read_alpha ..) (by omega)
  split
  · exact g.right.regular g.grids.2 (read_beta ..) (read_alpha ..) (by omega)
  split
  · exact g.left.infinite g.grids.1 (read_scaleCode ..) (read_delta ..) (by omega) (by omega)
  split
  · exact g.right.infinite g.grids.2 (read_scaleCode ..) (read_delta ..) (by omega) (by omega)
  exact g.bracket i j

end J2.TwoTen.Ten
