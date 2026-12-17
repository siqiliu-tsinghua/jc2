module

public import J2.TripleSeven.Point
public import J2.Check.Modular
public import J2.Check.Labels
public import J2.Check.Local

/-! # Coefficient grids for the two parities and all three leading pairs -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E : K}
  {σ : ℕ → K} {r s e : ℕ} {H : Heads r s} {l : List ℕ}

def beta := label 450
def alpha := label 451
def tau := label 452
def delta := label 453
def eps := label 454

def code (e i j : ℕ) := label ((if 7 < e then 225 else 0)+15*i+j)

def grid (r e : ℕ) (l : List ℕ) : Check.Table := fun i j =>
  if i+j ≤ e ∧ (i+j)%2 = e%2 then
    if i = 0 then (1,↑(l[j]?.getD 0))
    else if i+j = e ∧ (j = 0 ∨ j = r ∨ j = 2*r) then (0,0)
    else (code e i j,1)
  else (0,0)

def coords (P Q : Plane K) (c d t D E : K) (k : ℕ) : K :=
  if k = 450 then d else if k = 451 then c else if k = 452 then -t else
    if k = 453 then D else if k = 454 then E else
    entry (if k < 225 then P else Q) (k%225/15) (k%15)

def inputs (P Q : Plane K) (c d t D E : K) (k : ℕ) := coords P Q c d t D E (decode k)

theorem beta_read (P Q : Plane K) (c d t D E : K) :
    value (inputs P Q c d t D E) beta = d := by
  unfold inputs beta
  rw [value_label _ (by decide)]
  rfl

theorem alpha_read (P Q : Plane K) (c d t D E : K) :
    value (inputs P Q c d t D E) alpha = c := by
  unfold inputs alpha
  rw [value_label _ (by decide)]
  rfl

theorem tau_read (P Q : Plane K) (c d t D E : K) :
    value (inputs P Q c d t D E) tau = -t := by
  unfold inputs tau
  rw [value_label _ (by decide)]
  rfl

theorem delta_read (P Q : Plane K) (c d t D E : K) :
    value (inputs P Q c d t D E) delta = D := by
  unfold inputs delta
  rw [value_label _ (by decide)]
  rfl

theorem eps_read (P Q : Plane K) (c d t D E : K) :
    value (inputs P Q c d t D E) eps = E := by
  unfold inputs eps
  rw [value_label _ (by decide)]
  rfl

theorem Shape.grid (g : Shape P e d) (hh : Reads P l) (hb : e ≤ 14)
    (hl : e < l.length) (hc : ∀ i j, i ≤ 14 → j ≤ 14 → value σ (code e i j) = entry P i j)
    (hz : entry P e 0 = 0) (hf : r < e → entry P (e-r) r = 0)
    (hg : 2*r < e → entry P (e-2*r) (2*r) = 0) :
    Represents σ (TripleSeven.grid r e l) P := by
  intro i j
  unfold TripleSeven.grid
  split
  · rename_i he
    split
    · subst i
      simp [value_one,hh j (by omega)]
    split
    · rename_i hx
      rcases hx with ⟨_,rfl|hj|hj⟩
      · have := show i = e by omega
        simp [this,hz]
      · subst j
        have := show i = e-r by omega
        simp [this,hf (by omega)]
      · subst j
        have := show i = e-2*r by omega
        simp [this,hg (by omega)]
    simpa only [Int.cast_one,one_mul] using hc i j (by omega) (by omega)
  · rename_i hn
    have hx : entry P i j = 0 := by
      by_contra hu
      have ht := g.parity _ (MvPolynomial.mem_support_iff.mpr hu)
      change (idx i j 0 + idx i j 1)%2 = e%2 at ht
      rw [idx_left,idx_right] at ht
      exact hu (entry_zero g.degree (by omega))
    simp [hx]

theorem Reduced.grids (g : Reduced H P Q c d t D E) :
    Represents (inputs P Q c d t D E) (grid r r H.p) P ∧
      Represents (inputs P Q c d t D E) (grid r s H.q) Q := by
  have hh := H.ratio
  unfold Ratio at hh
  constructor
  · refine g.left.grid g.hp (by omega) H.hp ?_ g.p (by omega) (by omega)
    intro i j hi hj
    unfold inputs code
    rw [ite_eq_right (by omega : ¬ 7 < r),value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega
  · refine g.right.grid g.hq (by omega) H.hq ?_ g.q (fun _ => g.first) g.second
    intro i j hi hj
    unfold inputs code
    rw [ite_eq_left (by omega : 7 < s),value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega

def checkedSlots (db : Book) (l : List ℕ) (p : Check.Table) : Bool :=
  (List.range 14).all fun i => (List.range 15).all fun j => clears db l (p (i+1) j).1

def cleared (H : Heads r s) (db : Book) (l : List ℕ) :=
  clears db l alpha && clears db l beta && clears db l tau && clears db l delta &&
    clears db l eps && checkedSlots db l (grid r r H.p) && checkedSlots db l (grid r s H.q)

variable {db : Book}

theorem read_zero {p : Check.Table} (hp : Represents σ p P) (hd : Holds σ db)
    (hz : ∀ i ∈ l, value σ i = 0) (ht : checkedSlots db l p = true)
    (i : Fin 14) (j : Fin 15) : entry P (i.val+1) j.val = 0 := by
  have h₁ := List.all_eq_true.mp ht i.val (List.mem_range.mpr i.isLt)
  have h₂ := List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt)
  rw [← hp,hd.clears hz h₂,mul_zero]

theorem Reduced.impossible (g : Reduced H P Q c d t D E) (hd : Holds (inputs P Q c d t D E) db)
    (hz : ∀ i ∈ l, value (inputs P Q c d t D E) i = 0) (ht : cleared H db l = true) : False := by
  simp only [cleared,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hu⟩,hD⟩,hE⟩,hp⟩,hq⟩ := ht
  obtain ⟨i,hi⟩ := g.live
  have hn : sample P Q c d t D E i = 0 := by
    rcases i with i|⟨(_|_),i,j⟩
    · fin_cases i
      · exact (alpha_read ..).symm.trans (hd.clears hz ha)
      · exact (beta_read ..).symm.trans (hd.clears hz hb)
      · exact neg_eq_zero.mp ((tau_read ..).symm.trans (hd.clears hz hu))
      · exact (delta_read ..).symm.trans (hd.clears hz hD)
      · exact (eps_read ..).symm.trans (hd.clears hz hE)
    · exact read_zero g.grids.1 hd hz hp i j
    · exact read_zero g.grids.2 hd hz hq i j
  exact hi hn

end J2.TripleSeven
