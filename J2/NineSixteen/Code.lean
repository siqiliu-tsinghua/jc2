module

public import J2.NineSixteen.Model
public import J2.Check.Bigraded
public import J2.Check.Labels

/-! # 把九次与十六次两表及平方源编码为双线性方程 -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)
open Check
variable {t : Jet K} {σ : ℕ → K}

def slot (k i j : ℕ) := (if k = 9 then 16 + 10*i else 128 + 17*i)+j
def tag (k i j : ℕ) := label (slot k i j)

def read (P Q : Plane K) (t : Jet K) (n : ℕ) : K :=
  if n < 16 then
    if n = 3 then t.a else if n = 5 then t.b else if n = 7 then t.c else
    if n = 9 then t.d else t.e
  else if n < 128 then entry P ((n-16)/10) ((n-16)%10)
  else entry Q ((n-128)/17) ((n-128)%17)

def assign (P Q : Plane K) (t : Jet K) (n : ℕ) := read P Q t (decode n)

set_option maxRecDepth 4096 in
theorem at_tag (P Q : Plane K) (t : Jet K) (hi : i+j ≤ k) (hk : k = 9 ∨ k = 16) :
    value (assign P Q t) (tag k i j) = entry (if k = 9 then P else Q) i j := by
  unfold assign tag
  rw [value_label _ (by unfold slot; split <;> omega)]
  rcases hk with rfl|rfl
  · simp only [slot,ite_true,read]
    split_ifs <;> try omega
    congr 1 <;> omega
  simp only [slot,show (16:ℕ) ≠ 9 by decide,ite_false,read]
  split_ifs <;> try omega
  rw [show (128+17*i+j-128)/17 = i by omega,show (128+17*i+j-128)%17 = j by omega]

def absent (k i j : ℕ) : Bool :=
  if k = 9 then decide (i = 1 ∧ j = 0) else decide ((i = 0 ∧ j = 0) ∨ (i = 7 ∧ j = 1))

def grid (k : ℕ) : Check.Table := fun i j =>
  if k < i+j ∨ (i+j)%2 ≠ k%2 ∨ absent k i j then (1,0)
  else if i = 0 ∧ j = (if k = 9 then 1 else 2) then (1,1)
  else (tag k i j,1)

theorem encode (h : Shape P k)
    (hz : ∀ i j, absent k i j → entry P i j = 0)
    (hu : entry P 0 (if k = 9 then 1 else 2) = 1)
    (hc : ∀ i j, i+j ≤ k → value σ (tag k i j) = entry P i j) :
    Represents σ (grid k) P := by
  intro i j
  unfold grid
  split
  · rename_i he
    rcases he with hl|hl|hl
    · simp [entry_zero h.bound hl]
    · simp [h.missing hl]
    · simp [hz _ _ hl]
  rename_i he
  by_cases hf : i = 0 ∧ j = (if k = 9 then 1 else 2)
  · rw [ite_eq_left hf,hf.1,hf.2,hu]
    simp [value_one]
  rw [ite_eq_right hf]
  simp [hc _ _ (le_of_not_gt fun h => he (.inl h))]

def offsetGrid : Check.Table := fun i j =>
  if i = 0 ∧ j = 1 then (1,1)
  else if (i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 11) ∧ j = 0 then (label i,1)
  else (1,0)

theorem at_offsetGrid (P Q : Plane K) (t : Jet K) :
    Represents (assign P Q t) offsetGrid (move t) := by
  intro i j
  have hy : entry (y K) i j = if 0 = i ∧ 1 = j then 1 else 0 := by
    simpa using entry_xy_one (K := K) 0 i j
  simp only [move,entry_add,entry_scale,entry_x,hy,offsetGrid]
  split
  · rename_i he
    simp [he.1,he.2,value_one]
  split
  · rename_i he
    obtain ⟨hi,rfl⟩ := he
    unfold assign
    simp only [Int.cast_one,one_mul]
    rw [value_label _ (by omega)]
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [read]
  rename_i he
  simp only [Int.cast_zero,zero_mul]
  split_ifs <;> first | omega | simp

def source (i j : ℕ) : Row :=
  (List.range (i+1)).flatMap fun b =>
    (List.range (j+1)).flatMap fun a =>
      pairRow (offsetGrid b a) (offsetGrid (i-b) (j-a)) (-2)

theorem source_eq (h : Represents σ offsetGrid (move t)) (i j : ℕ) :
    rowValue σ (source i j) = -(entry (C 2*move t^2) i j) := by
  unfold Represents at h
  rw [entry_scale,sq,entry_mul]
  simp only [source,row_range,row_pair,h,Int.cast_neg,Int.cast_ofNat,Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  simp [mul_assoc]

theorem shift_entry (P : Plane K) (i j : ℕ) :
    entry (y K*P) i (j+1) = entry P i j := by
  have he : idx i j + Finsupp.single 1 1 = idx i (j+1) := exp_ext (by simp) (by simp)
  rw [entry,y,coeff_X_mul',ite_eq_left (by simp),← he,add_tsub_cancel_right]
  rfl

def area (i j : ℕ) : Row := localRow 9 16 (grid 9) (grid 16) i (j+1) ++ source i j

theorem Model.area (h : Model P Q t) (i j : ℕ) :
    rowValue (assign P Q t) (NineSixteen.area i j) = 0 := by
  have hp : Represents (assign P Q t) (grid 9) P := by
    apply encode h.left _ h.p (fun _ _ he => at_tag P Q t he (.inl rfl))
    intro i j he
    simp [absent] at he
    rw [he.1,he.2,h.one]
  have hq : Represents (assign P Q t) (grid 16) Q := by
    apply encode h.right _ h.q (fun _ _ he => at_tag P Q t he (.inr rfl))
    intro i j he
    simp [absent] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.zero
    · exact h.shear
  have ha {σ : ℕ → K} (r s : Row) : rowValue σ (r++s) = rowValue σ r + rowValue σ s := by
    simp [rowValue]
  rw [NineSixteen.area,ha (σ := assign P Q t),local_row hp hq,shift_entry,h.jac,
    source_eq (at_offsetGrid P Q t),add_neg_cancel]

def extra (n : ℕ) : List Row :=
  if n = 3 then [[(tag 9 3 0,1,1),(label 3,1,-1)]]
  else if n = 5 then [[(tag 9 5 0,1,1),(label 5,1,-1),(label 3,tag 9 2 1,-1)]]
  else []

def rows (n : ℕ) : List Row :=
  extra n ++ (if n = 0 then (List.range 10).map fun i => 2*i+4
    else (List.range (12-(n+1)/2)).map fun i => n%2+2*i).map (area n)

def Satisfies (σ : ℕ → K) (rs : List Row) := ∀ r ∈ rs, rowValue σ r = 0

theorem Model.rows (h : Model P Q t) (n : ℕ) : Satisfies (assign P Q t) (NineSixteen.rows n) := by
  let ρ := assign P Q t
  have hv (i j : ℕ) (hi : i+j ≤ 9) : value ρ (tag 9 i j) = entry P i j :=
    at_tag P Q t hi (.inl rfl)
  have ha : value ρ (label 3) = t.a := value_label (read P Q t) (by decide : 3 < 512)
  have hb : value ρ (label 5) = t.b := value_label (read P Q t) (by decide : 5 < 512)
  intro r hr
  rcases List.mem_append.mp hr with he|he
  · change r ∈ extra n at he
    change rowValue ρ r = 0
    unfold extra at he
    split_ifs at he <;> simp only [List.mem_singleton,List.not_mem_nil] at he
    · subst r
      simp [rowValue,hv 3 0 (by decide),value_one,ha,h.three,h.p]
    · subst r
      simp [rowValue,hv 5 0 (by decide),hv 2 1 (by decide),value_one,ha,hb,h.five,h.p]
      ring
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact h.area n j

end J2.NineSixteen
