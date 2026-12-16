module

public import J2.Check.Local
public import J2.Check.Cascade
public import J2.Check.Labels
public import J2.Check.Target

/-! # Rows for the angular equations and the first six layers -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open Check

def code (s i j : ℕ) := label ((s-7)*81+i*9+j)
def lead := label 200
def quad := label 201
def cube := label 202
def quart := label 203
def slope := label 204
def intercept := label 205
def last := label 206

def grid (s : ℕ) : Check.Table := fun i j =>
  if i+j ≤ s then
    if i = 0 ∧ j = s then (1,1)
    else if i+2*j < 4 ∨ i = s ∧ j = 0 ∨ s = 8 ∧ i = 1 ∧ j = 7 then (0,0)
    else (code s i j,1)
  else (0,0)

def cornerRows : System := fun _ j =>
  localRow 7 8 (grid 7) (grid 8) 0 j ++ if j = 4 then [(lead,1,-1)] else []

/-- Terms of minus y times the source. The first two labels are kept
    separate to allow independent substitutions of the leading scalar
    and the coefficients of the common translation. -/
abbrev Item := ℕ × ℕ × ℤ × ℕ × ℕ

def terms (a u v w b c t : ℕ) : List Item := [
  (a,1,-1,0,4),
  (a,u,3,2,3),(a,v,3,3,3),(a,w,3,4,3),
  (a,u^2,-3,4,2),(a,u*v,-6,5,2),(a,v^2,-3,6,2),
  (a,u*w,-6,6,2),(a,v*w,-6,7,2),(a,w^2,-3,8,2),
  (a,u^3,1,6,1),(a,u^2*v,3,7,1),(a,u^2*w,3,8,1),
  (a,u*v^2,3,8,1),(a,u*v*w,6,9,1),(a,v^3,1,9,1),
  (a,u*w^2,3,10,1),(a,v^2*w,3,10,1),(a,v*w^2,3,11,1),(a,w^3,1,12,1),
  (b,1,-1,8,2),(b,u,1,10,1),(b,v,1,11,1),(b,w,1,12,1),
  (c,1,-1,12,1),(t,1,-1,13,1)]

def select (i j : ℕ) : List Item → Row
  | [] => []
  | (a,b,z,r,l)::s => if r = i ∧ l = j then (a,b,z)::select i j s else select i j s

def system : System := fun i j =>
  if i = 2 ∧ j = 71 then [(code 7 2 1,1,1),(code 7 0 2,quad,2)]
  else if i = 4 ∧ j = 70 then [(code 7 4 0,1,1),(code 7 0 2,quad^2,-1)]
  else localRow 7 8 (grid 7) (grid 8) i j ++
    select i j (terms lead quad cube quart slope intercept last)

end J2.SevenEight
