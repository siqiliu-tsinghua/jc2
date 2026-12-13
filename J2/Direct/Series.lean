module

public import J2.Direct.Scale
public import J2.Check.Labels

/-! # Representing the four differential equations of a direct triple -/

@[expose] public section
namespace J2.Direct
open Check

abbrev Series := ℕ → Term

def line (p : Series) (j : ℕ) (u : ℤ) : Row := pairRow (p j) (1,1) u

def productRow (p q : Series) (j : ℕ) (u : ℤ) : Row :=
  (List.range (j+1)).flatMap fun l =>
    pairRow (p l) (q (j-l+1)) (u * (↑(j-l:ℕ)+1))

def leadingRow (k : ℕ) (g : Term) : Row :=
  pairRow g g (12*(2*(k:ℤ)+1)^2) ++
  pairRow g (1,1) (-12*(2*(k:ℤ)+1)*(k+1)) ++
  pairRow (1,1) (1,1) (((k:ℤ)+1)*(3*k+2))

def equations (k : ℕ) (A B C D E : Series) : Check.System := fun i j =>
  if i = 0 then leadingRow k (B (2*k+1))
  else if j = 0 then []
  else if i = 1 then line C j (2*(j:ℤ)-2) ++ line A j (1-3*(j:ℤ))
  else if i = 2 then line D j (2*(j:ℤ)-1) ++ line B j (-3*(j:ℤ)) ++
    productRow C A j (-2) ++ productRow A C j 1
  else if i = 3 then line E j (2*(j:ℤ)) ++ productRow C B j (-2) ++
    productRow D A j (-1) ++ productRow A D j 1
  else productRow D B j 1 ++ productRow A E j (-1)

variable {K : Type*} [Field K] {σ : ℕ → K} {A B C D E : Series}
  {k : ℕ} {a b c d e : ℕ → K}

def Reads (σ : ℕ → K) (p : Series) (f : ℕ → K) : Prop :=
  ∀ j, ((p j).2:K)*value σ (p j).1 = f j

theorem append_value (σ : ℕ → K) (u v : Row) :
    rowValue σ (u ++ v) = rowValue σ u + rowValue σ v := by simp [rowValue]

theorem Reads.single (h : Reads σ A a) (j : ℕ) (u : ℤ) :
    rowValue σ (line A j u) = (u:K)*a j := by
  rw [line,row_pair,h,value_one,Int.cast_one,one_mul,mul_one]

theorem Reads.product (ha : Reads σ A a) (hb : Reads σ B b) (j : ℕ) (u : ℤ) :
    rowValue σ (productRow A B j u) = (u:K)*mix a b j := by
  rw [productRow,row_range,mix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [row_pair,ha,hb]
  push_cast
  ring

theorem Rows.solution (h : Rows k a b c d e) (hm : a (k+1) = 1)
    (ha : Reads σ A a) (hb : Reads σ B b) (hc : Reads σ C c)
    (hd : Reads σ D d) (he : Reads σ E e) : Solution σ (equations k A B C D E) := by
  intro i j
  unfold equations
  split
  · have ht := h.top
    rw [hm,leading] at ht
    simp only [leadingRow,append_value,row_pair,hb (2*k+1),value_one]
    push_cast
    linear_combination ht
  split
  · simp [rowValue]
  have hj : 0 < j := by omega
  split
  · rw [append_value,hc.single,ha.single]
    push_cast
    linear_combination h.third j hj
  split
  · simp only [append_value,hd.single,hb.single,hc.product ha,ha.product hc]
    push_cast
    linear_combination h.second j hj
  split
  · simp only [append_value,he.single,hc.product hb,hd.product ha,ha.product hd]
    push_cast
    linear_combination h.first j hj
  rw [append_value,hd.product hb,ha.product he]
  push_cast
  linear_combination h.zero j hj

end J2.Direct
