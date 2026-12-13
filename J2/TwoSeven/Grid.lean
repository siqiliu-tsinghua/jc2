module

public import J2.TwoSeven.Normalize
public import J2.Check.Modular
public import J2.Check.Labels
public import J2.Check.Local

/-! # Encoding the finite bracket by prime labels -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Check

variable {K : Type*} [Field K] {P Q : Plane K} {h d : K} {σ : ℕ → K} {e : ℕ} {l : List ℕ}

def rise := label 400
def delta := label 401

def code (e i j : ℕ) := label ((e-2)*200+25*i+j)

def grid (e : ℕ) (l : List ℕ) : Check.Table := fun i j =>
  if Slot e i j then
    if i = 0 then (1,↑(l[(7*e-j)/2]?.getD 0))
    else if j = 7*e+i then (rise^i,↑(e.choose i))
    else if i = e ∧ j = 0 ∨ e = 3 ∧ i = 1 ∧ j = 14 then (0,0)
    else (code e i j,1)
  else (0,0)

def coords (P Q : Plane K) (h d : K) (k : ℕ) : K :=
  if k = 400 then h else if k = 401 then d else
    entry (if k < 200 then P else Q) (k%200/25) (k%25)

def inputs (P Q : Plane K) (h d : K) (k : ℕ) := coords P Q h d (decode k)

theorem rise_read (P Q : Plane K) (h d : K) : value (inputs P Q h d) rise = h := by
  unfold inputs rise
  rw [value_label _ (by decide)]
  rfl

theorem delta_read (P Q : Plane K) (h d : K) : value (inputs P Q h d) delta = d := by
  unfold inputs delta
  rw [value_label _ (by decide)]
  rfl

theorem Window.grid (g : Window P e h) (hh : Reading P e l) (hb : e ≤ 3)
    (hl : 7*e < 2*l.length) (hr : value σ rise = h) (hc : ∀ i j, i ≤ 6 → j < 25 →
      value σ (code e i j) = entry P i j)
    (hz : entry P e 0 = 0) (hf : e = 3 → entry P 1 14 = 0) :
    Represents σ (TwoSeven.grid e l) P := by
  intro i j
  unfold TwoSeven.grid
  split
  · rename_i hs
    unfold Slot at hs
    split
    · subst i
      rw [show entry P 0 j = (↑(l[(7*e-j)/2]?.getD 0) : K) by
        simpa only [show 7*e-2*((7*e-j)/2) = j by omega] using hh ((7*e-j)/2) (by omega)]
      simp [value_one]
    split
    · subst j
      simp [value_pow,hr,g.lead]
    split
    · rename_i hx
      rcases hx with ⟨rfl,rfl⟩ | ⟨he,rfl,rfl⟩
      · simp [hz]
      · simp [hf he]
    simpa only [Int.cast_one,one_mul] using hc i j (by omega) (by omega)
  · rename_i hn
    simp [g.off hn]

theorem Reduced.grids (g : Reduced P Q h d) :
    Represents (inputs P Q h d) (grid 2 headP) P ∧ Represents (inputs P Q h d) (grid 3 headQ) Q := by
  constructor
  · refine g.hp.grid g.left (by decide) (by decide) (rise_read ..) ?_ g.p (by omega)
    intro i j hi hj
    unfold inputs code
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    simp only [ite_eq_right (show 25*i+j ≠ 400 by omega),ite_eq_right (show 25*i+j ≠ 401 by omega),
      ite_eq_left (show 25*i+j < 200 by omega),show (25*i+j)%200/25 = i by omega,
      show (25*i+j)%25 = j by omega]
  · refine g.hq.grid g.right (by decide) (by decide) (rise_read ..) ?_ g.q (fun _ => g.extra)
    intro i j hi hj
    unfold inputs code
    norm_num
    rw [value_label _ (by omega)]
    unfold coords
    simp only [ite_eq_right (show 200+25*i+j ≠ 400 by omega),
      ite_eq_right (show 200+25*i+j ≠ 401 by omega),ite_eq_right (show ¬200+25*i+j < 200 by omega),
      show (200+25*i+j)%200/25 = i by omega,show (200+25*i+j)%25 = j by omega]

def checkedSlots (db : Book) (l : List ℕ) (p : Check.Table) : Bool :=
  (List.range 6).all fun i => (List.range 25).all fun j => clears db l (p (i+1) j).1

def cleared (db : Book) (l : List ℕ) :=
  clears db l rise && clears db l delta &&
    checkedSlots db l (grid 2 headP) && checkedSlots db l (grid 3 headQ)

variable {db : Book}

theorem read_zero {p : Check.Table} (hp : Represents σ p P) (hd : Holds σ db)
    (hz : ∀ i ∈ l, value σ i = 0) (ht : checkedSlots db l p = true)
    (i : Fin 6) (j : Fin 25) : entry P (i.val+1) j.val = 0 := by
  have h₁ := List.all_eq_true.mp ht i.val (List.mem_range.mpr i.isLt)
  have h₂ := List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt)
  rw [← hp,hd.clears hz h₂,mul_zero]

theorem Reduced.impossible (g : Reduced P Q h d) (hd : Holds (inputs P Q h d) db)
    (hz : ∀ i ∈ l, value (inputs P Q h d) i = 0) (ht : cleared db l = true) : False := by
  simp only [cleared,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hr,hδ⟩,hp⟩,hq⟩ := ht
  obtain ⟨i,hi⟩ := g.live
  have hn : sample P Q h d i = 0 := by
    rcases i with (_|_)|⟨(_|_),i,j⟩
    · exact (rise_read ..).symm.trans (hd.clears hz hr)
    · exact (delta_read ..).symm.trans (hd.clears hz hδ)
    · exact read_zero g.grids.1 hd hz hp i j
    · exact read_zero g.grids.2 hd hz hq i j
  exact zero_ne_one (hn.symm.trans hi)

end J2.TwoSeven
