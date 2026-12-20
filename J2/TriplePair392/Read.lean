module

public import J2.TriplePair392.Tap

/-! # Reading the finite bracket from the polynomial equation -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

variable {s t' : Site} {p q : Row K}

def slot (i : ℕ) (j : ℤ) (P : Plane K) := takeW (49+i) j (coeffX P i)

theorem slot_add (i : ℕ) (j : ℤ) (P Q : Plane K) :
    slot i j (P+Q) = slot i j P + slot i j Q := by
  rw [slot,slot,slot,coeffX_add,takeW_add]

@[simp] theorem slot_zero (i : ℕ) (j : ℤ) : slot i j (0:Plane K) = 0 := by
  have hz : coeffX (0:Plane K) i = 0 := by
    rw [← map_zero (vertical (K := K)),coeffX_vertical]
    simp
  rw [slot,hz,takeW_zero]

theorem slot_cell (i : ℕ) (j : ℤ) (p q : Row K) (hs : s ∈ grid10) (ht : t' ∈ grid14) :
    slot i j (op (term 5 p s) (term 7 q t')) =
      if hit i j (s,t') then pay p q (s,t') * (-2)^(49+i) else 0 := by
  have he (P : Plane K) : coeffX (x K * P) (i+1) = coeffX P i := by
    simpa [add_comm] using coeffX_pad P 1 i
  rw [slot,← he,op_cell p q hs ht,coeffX_x_vertical]
  by_cases hi : s.1+t'.1 = i+1
  · rw [ite_eq_left hi.symm]
    have h₁ := fits_site (sites5.symm ▸ hs : s ∈ sites 5)
    have h₂ := fits_site (sites7.symm ▸ ht : t' ∈ sites 7)
    have hw : 5*4+s.1+(7*4+t'.1) = 49+i := by omega
    have hf := h₁.add h₂
    rw [hw] at hf
    rw [show 48+(s.1+t'.1) = 49+i by omega,takeW_term hf]
    simp [hit,hi]
  · simp [hit,hi,Ne.symm hi]

private theorem sum_left (i : ℕ) (j : ℤ) (p : Row K) (Q : Plane K) (l : List Site) :
    slot i j (op (plane 5 p l) Q) =
      (l.map fun s => slot i j (op (term 5 p s) Q)).sum := by
  induction l with
  | nil => simp [plane,op,jac]
  | cons s l ih =>
    have he (A B : Plane K) : op (A+B) Q = op A Q + op B Q := by
      simp only [op,jac_add_left,map_add]
      ring
    rw [plane,List.map_cons,List.sum_cons,he,slot_add,← plane,ih,List.map_cons,List.sum_cons]

private theorem sum_right (i : ℕ) (j : ℤ) (q : Row K) (P : Plane K) (l : List Site) :
    slot i j (op P (plane 7 q l)) =
      (l.map fun s => slot i j (op P (term 7 q s))).sum := by
  induction l with
  | nil => simp [plane,op,jac]
  | cons s l ih =>
    have he (A B : Plane K) : op P (A+B) = op P A + op P B := by
      simp only [op,jac_add_right,map_add]
      ring
    rw [plane,List.map_cons,List.sum_cons,he,slot_add,← plane,ih,List.map_cons,List.sum_cons]

private theorem filter_pay (p q : Row K) (i : ℕ) (j : ℤ) (l : List Pair) :
    ((l.filter (hit i j)).map (pay p q)).sum * (-2)^(49+i) =
      (l.map fun a => if hit i j a then pay p q a*(-2)^(49+i) else 0).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    by_cases he : hit i j s <;> simp [he,add_mul,ih]

theorem slot_op (p q : Row K) (i : ℕ) (j : ℤ) :
    slot i j (op (plane 5 p grid10) (plane 7 q grid14)) =
      bracket p q i j * (-2)^(49+i) := by
  rw [bracket,pick,filter_pay,pairs,sum_flat,sum_left]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [sum_right,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact slot_cell i j p q hs ht

end J2.TriplePair392
