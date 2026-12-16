module

public import J2.Check.Modular

/-! # Indexed lookup for checking large systems of bilinear equations -/

@[expose] public section
noncomputable section
namespace J2.Check

/-- Only the contents of a selected bucket matter for soundness. The index
    may even omit entries, since an unsolved variable represents itself. -/
inductive Index where
  | leaf (db : Book)
  | fork (l r : Index)

namespace Index

def build : ℕ → ℕ → Book → Index
  | 0, _, db => .leaf db
  | n+1, w, db =>
    .fork (build n (2*w) (db.filter fun f => f.1 / w % 2 == 0))
          (build n (2*w) (db.filter fun f => f.1 / w % 2 != 0))

def bucket : Index → ℕ → Book
  | .leaf db, _ => db
  | .fork l r, i => if i % 2 == 0 then l.bucket (i/2) else r.bucket (i/2)

def find (t : Index) (x : ℕ) : ℕ × Sum :=
  if x == 1 then (1,[(1,1)]) else lookup x (t.bucket (x/2))

def expand (t : Index) (d : ℕ) : Row → Sum
  | [] => []
  | (x,y,a)::r => add (product d a (t.find x) (t.find y) x y) (expand t d r)

def rows (t : Index) (S : System) (l : Lines) : List Sum :=
  l.map fun (i,j,d) => t.expand d (S i j)

variable {K : Type*} [Field K] {σ : ℕ → K} {db : Book} {S : System} {t : Index}

def Valid (σ : ℕ → K) (t : Index) := ∀ i, Holds σ (t.bucket i)

theorem valid_build (hd : Holds σ db) (n w : ℕ) : Valid σ (build n w db) := by
  induction n generalizing db w with
  | zero => exact fun _ => hd
  | succ n ih =>
    intro i
    rw [build,bucket]
    split <;> apply ih <;> exact fun f hf => hd f (List.mem_filter.mp hf).1

theorem Valid.find (h : Valid σ t) (x : ℕ) :
    eval σ (t.find x).2 = ((t.find x).1:K)*value σ x := by
  unfold Index.find
  split
  · rename_i he
    simp [eq_of_beq he,eval]
  exact (h _).lookup x

theorem Valid.expand (h : Valid σ t) (d : ℕ) (r : Row) :
    eval σ (t.expand d r) = (d:K)*rowValue σ r := by
  induction r with
  | nil => simp [Index.expand,eval,rowValue]
  | cons a r ih =>
    obtain ⟨x,y,a⟩ := a
    rw [Index.expand,eval_add,eval_product _ _ (h.find x) (h.find y),ih]
    simp only [rowValue,List.map_cons,List.sum_cons,mul_add]

theorem Valid.rows (h : Valid σ t) (hs : Solution σ S) (l : Lines) :
    Zeroes σ (t.rows S l) := by
  intro q hq
  obtain ⟨⟨i,j,d⟩,_,rfl⟩ := List.mem_map.mp hq
  rw [h.expand,hs i j,mul_zero]

end Index

def indexedStage (p : ℕ) (S : System) (db : Book) (l : Lines) (fresh : Book) (cs : List Combo) :=
  modBatch p ((Index.build 7 2 db).rows S l) fresh cs

theorem Solution.indexedStage {K : Type*} [Field K] {σ : ℕ → K} {db fresh : Book} {S : System}
    {p : ℕ} [CharP K p] {cs : List Combo} {l : Lines} (h : Solution σ S) (hd : Holds σ db)
    (he : Check.indexedStage p S db l fresh cs = true) : Holds σ fresh :=
  ((Index.valid_build hd 7 2).rows h l).modBatch he

end J2.Check
