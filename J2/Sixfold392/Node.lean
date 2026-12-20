module

public import J2.Sixfold392.Ink

/-! # Expanding the lifted terms before the two bilinear products -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

structure Node where
  src : Cell
  pad : Bool
  deriving DecidableEq, Repr

def nodes (s : Cell) : List Node :=
  if s.odd ∧ extra s.i then [⟨s,false⟩,⟨s,true⟩] else [⟨s,false⟩]

def Node.bin (r : Node) : Bin :=
  if r.pad then ⟨r.src.i+3,r.src.j,0⟩ else r.src.bin

def Node.co (f : Cell → K) (d : K) (r : Node) :=
  if r.src.i = 0 then 1 else if r.pad then d*f r.src else f r.src

def line (f : Cell → K) (d : K) (V : Plane K) (r : Node) :=
  C (r.co f d)*r.bin.val V

def expand (f : Cell → K) (d : K) (V : Plane K) (L : List Node) :=
  (L.map (line f d V)).sum

def start : Node := ⟨⟨0,6,false⟩,false⟩
def tail6 := cells6.flatMap nodes
def tail7 := cells7.flatMap nodes

variable {f₁ g₁ : Cell → K}

theorem expand_one (s : Cell) (hs : s.i ≠ 0) :
    expand f₁ d V (nodes s) = x K^s.i*(C (f₁ s)*part V d s) := by
  obtain ⟨i,j,(_|_)⟩ := s <;> change i ≠ 0 at hs <;> by_cases he : extra i <;>
    simp [expand,nodes,line,Node.co,Node.bin,Bin.val,Cell.bin,hs,he,part,liftY,
      show (i=19 ∨ i=23) = extra i from rfl,pow_add] <;> ring

theorem expand_eq (L : List Cell) (h : ∀ s ∈ L, s.i ≠ 0) :
    expand f₁ d V (L.flatMap nodes) = build V d f₁ L := by
  induction L with
  | nil => simp [expand,build]
  | cons s L ih =>
    simp only [List.flatMap_cons,expand,List.map_append,List.sum_append]
    exact congrArg₂ (· + ·) (expand_one _ (h _ (List.mem_cons_self ..)))
      (ih fun _ hs => h _ (List.mem_cons_of_mem _ hs))

theorem first6 : expand f₁ d V (start::tail6) = V^6+build V d f₁ (cells 6) := by
  change line _ _ _ _ + expand _ _ _ _ = _
  rw [tail6,expand_eq _ (by decide +kernel)]
  simp [line,start,Node.co,Node.bin,Cell.bin,Bin.val,cells]

theorem left6 : expand f₁ d V tail6 = build V d f₁ (cells 6) :=
  expand_eq cells6 (by decide +kernel)

theorem right7 : expand g₁ d V tail7 = build V d g₁ (cells 7) :=
  expand_eq cells7 (by decide +kernel)

theorem Node.limit (s : Node) : s.bin.o ≤ 1 := by
  obtain ⟨⟨i,j,(_|_)⟩,(_|_)⟩ := s <;> simp [Node.bin,Cell.bin]


end J2.Sixfold392
