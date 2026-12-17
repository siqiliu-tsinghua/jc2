module

public import J2.Mother26.Angle.Chain

/-! # Candidate coefficient tables for the two Euler equations

The four lists give f₁…f₁₁, g₁…g₁₆, k₁…k₁₁ and eleven
homogeneous residuals starting at weight 12. All are expanded in the
coefficients of the auxiliary polynomial l. -/

@[expose] public section
namespace J2.Mother26.Angle

structure Model where
  f : List Terms
  g : List Terms
  k : List Terms
  residual : List Terms

def line (d : ℕ) (data : List Terms) (i : ℕ) :=
  if i = 0 then (1,1) else if i ≤ d then pack i (data[i-1]?.getD []) else (0,0)

def Model.F (m : Model) := line 11 m.f
def Model.G (m : Model) := line 16 m.g
def Model.S (m : Model) := line 11 m.k
def Model.E (m : Model) (i : ℕ) :=
  if i < 12 then (0,0) else pack i (m.residual[i-12]?.getD [])

def Model.inputs (m : Model) : Table :=
  (List.range 11).reverse.map fun j => (j+12,m.E (j+12))

def aux : ℕ → Word
  | 0 => (1,1)
  | 1 => atom 0 1
  | 2 => atom 207 1
  | 3 => atom 5 1
  | 4 => atom 46 1
  | 5 => atom 1179 1
  | 6 => atom 1 1
  | _ => (0,0)

def factor (m i j : ℕ) := (27+(37-m)*i+j)%37

def conv (a : ℕ → ℕ → ℕ) (u v : ℕ → Word) (n : ℕ) : ℕ → Word
  | 0 => (0,0)
  | i+1 =>
    let c := a i (n-i)
    plus (times (c,c) (times (u i) (v (n-i)))) (conv a u v n i)

def Model.checkRow (m : Model) (i : ℕ) : Bool :=
  valid 6200 (plus (conv (factor 3) m.F aux i (i+1)) (times (10,10) (m.G i))) &&
  valid 6200 (plus (plus (conv (factor 2) m.G aux i (i+1))
    (conv (fun _ _ => 10) m.F m.F i (i+1))) (times (10,10) (m.E i))) &&
  (decide (11 < i) ||
    (valid 6200 (plus (conv (fun _ _ => 1) m.S m.S i (i+1)) (times (36,36) (m.F i))) &&
    ((27*27+135*i+31*i*i)%37 != 0)))

def Model.check (m : Model) := (List.range 22).all fun j => m.checkRow (j+1)

end J2.Mother26.Angle
