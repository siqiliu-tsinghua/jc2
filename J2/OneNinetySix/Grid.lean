module

public import J2.OneNinetySix.Normalize
public import J2.Check.Modular
public import J2.Check.Labels
public import J2.Check.Local

/-! # Encoding the two triangular coefficient tables and five source parameters -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E : K}
  {σ : ℕ → K} {e : ℕ} {l : List ℕ}

def beta := label 300
def alpha := label 301
def tau := label 302
def delta := label 303
def eps := label 304

def code (e i j : ℕ) := label ((e-4)*64+8*i+j)

def grid (e : ℕ) (l : List ℕ) : Check.Table := fun i j =>
  if i+j ≤ e then
    if i = 0 then (1,↑(l[j]?.getD 0))
    else if i = e ∧ j = 0 ∨ e = 7 ∧ i = 3 ∧ j = 4 then (0,0)
    else (code e i j,1)
  else (0,0)

def coords (P Q : Plane K) (c d t D E : K) (k : ℕ) : K :=
  if k = 300 then d else if k = 301 then c else if k = 302 then -t else
    if k = 303 then D else if k = 304 then E else
    entry (if k < 192 then P else Q) (k%192/8) (k%8)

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

theorem Shape.grid (g : Shape P e c d) (hh : Reads P l) (hb : e ≤ 7)
    (hl : e < l.length) (hc : ∀ i j, i ≤ 7 → j ≤ 7 → value σ (code e i j) = entry P i j)
    (hz : entry P e 0 = 0) (hf : e = 7 → entry P 3 4 = 0) :
    Represents σ (OneNinetySix.grid e l) P := by
  intro i j
  unfold OneNinetySix.grid
  split
  · split
    · subst i
      simp [value_one,hh j (by omega)]
    split
    · rename_i hx
      rcases hx with ⟨rfl,rfl⟩ | ⟨he,rfl,rfl⟩
      · simp [hz]
      · simp [hf he]
    simpa only [Int.cast_one,one_mul] using hc i j (by omega) (by omega)
  · rename_i hn
    simp [g.off (Nat.lt_of_not_ge hn)]

theorem Reduced.grids (g : Reduced P Q c d t D E) :
    Represents (inputs P Q c d t D E) (grid 4 topP) P ∧
      Represents (inputs P Q c d t D E) (grid 7 topQ) Q := by
  constructor
  · refine g.left.grid g.hp (by decide) (by decide) ?_ g.p (by omega)
    intro i j hi hj
    unfold inputs code
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega
  · refine g.right.grid g.hq (by decide) (by decide) ?_ g.q (fun _ => g.extra)
    intro i j hi hj
    unfold inputs code
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    split_ifs <;> first | omega | congr 1 <;> omega

def checkedSlots (db : Book) (l : List ℕ) (p : Check.Table) : Bool :=
  (List.range 7).all fun i => (List.range 8).all fun j => clears db l (p (i+1) j).1

def cleared (db : Book) (l : List ℕ) :=
  clears db l alpha && clears db l beta && clears db l tau && clears db l delta &&
    clears db l eps && checkedSlots db l (grid 4 topP) && checkedSlots db l (grid 7 topQ)

variable {db : Book}

theorem read_zero {p : Check.Table} (hp : Represents σ p P) (hd : Holds σ db)
    (hz : ∀ i ∈ l, value σ i = 0) (ht : checkedSlots db l p = true)
    (i : Fin 7) (j : Fin 8) : entry P (i.val+1) j.val = 0 := by
  have h₁ := List.all_eq_true.mp ht i.val (List.mem_range.mpr i.isLt)
  have h₂ := List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt)
  rw [← hp,hd.clears hz h₂,mul_zero]

theorem Reduced.impossible (g : Reduced P Q c d t D E) (hd : Holds (inputs P Q c d t D E) db)
    (hz : ∀ i ∈ l, value (inputs P Q c d t D E) i = 0) (ht : cleared db l = true) : False := by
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
  exact zero_ne_one (hn.symm.trans hi)

end J2.OneNinetySix
