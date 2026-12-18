module

public import J2.Check.Labels
public import J2.Check.PackedStage

/-! # Bilinear coefficient equations for the mixed terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Check
namespace Board

abbrev Grid := ℕ → ℕ → ℕ

def slot (n k : ℕ) := label (50*n+k)

def pi (n k : ℕ) := if 3*k ≤ 12+n then slot n k else 0
def qi (n k : ℕ) := if 3*k ≤ 16+n then slot n (7+k) else 0
def ui (n k : ℕ) := slot n (14+k)
def li (n k : ℕ) := slot n (18+k)
def ai (n k : ℕ) := slot n (24+k)
def hi (n k : ℕ) := slot n (30+k)
def bi (n k : ℕ) := slot n (36+k)
def fi (n : ℕ) := slot n 42
def si (n : ℕ) := slot n 43
def di (n : ℕ) := if n < 4 then slot n 44 else 0

def param := slot 0 45
def defect := slot 0 46
def key := slot 0 47
def jac := slot 0 48

def atom (x y : ℕ) (t : ℤ) : Row :=
  if x = 0 ∨ y = 0 ∨ t = 0 then [] else [(x,y,t)]

def mix (p q : Grid) (n k : ℕ) (t : ℕ → ℕ → ℤ) : Row :=
  (List.range (n+1)).flatMap fun i => (List.range (k+1)).flatMap fun j =>
    atom (p i j) (q (n-i) (k-j)) (t i j)

def scalar (p q : ℕ → ℕ) (n : ℕ) (t : ℕ → ℤ) : Row :=
  (List.range (n+1)).flatMap fun i => atom (p i) (q (n-i)) (t i)

def equation (r : Row) (c : ℕ) : Row := r ++ atom c 1 (-1)

def product (p q : Grid) (n k : ℕ) (target : Grid) :=
  equation (mix p q n k fun _ _ => 1) (target n k)

def jacobian (n k : ℕ) := equation (mix pi qi n k fun i j =>
    (6-(j:ℤ))*(16+↑(n-i:ℕ)-3*↑(k-j:ℕ))-(8-↑(k-j:ℕ))*(12+i-3*j))
  (if n = 0 ∧ k = 9 then jac else 0)

def origins : ℕ → Row
  | 46 => [(fi 0,1,1),(1,1,-1)]
  | 47 => [(key,param,1),(key,1,-1),(1,1,1)]
  | 48 => [(key,defect,2),(defect,1,2),(1,1,9)]
  | 49 => [(pi 0 1,1,1),(param,1,-3)]
  | 50 => [(pi 0 2,1,1),(param,param,-3),(defect,1,-1)]
  | 51 => [(pi 0 3,1,3),(param,pi 0 2,-1),(param,defect,-2),(defect,1,-3)]
  | 52 => [(pi 0 4,1,18),(defect,defect,-2),(defect,1,9),(param,defect,-18)]
  | _ => []

def system : System := fun n k =>
  if n ≤ 4 then
    if k < 12 then jacobian n k
    else if k < 16 then product pi ui n (k-12) qi
    else if k < 22 then product pi pi n (k-16) hi
    else if k < 28 then product qi qi n (k-22) bi
    else if k < 34 then product hi li n (k-28) bi
    else if k < 40 then product qi ai n (k-34) hi
    else if k = 40 then equation (scalar fi fi n fun _ => 1) (si n)
    else if k = 41 then equation (scalar fi si n fun _ => 1) (pi n 0)
    else if k = 42 then equation (scalar fi (pi · 0) n fun _ => 1) (qi n 0)
    else if k = 43 then equation (scalar (pi · 0) di n fun i => 3*↑(n-i:ℕ)-30-2*i) (pi n 1)
    else if k = 44 ∧ n ≤ 3 then (mix bi qi n n fun _ _ => 1) ++ (mix hi hi n n fun _ _ => -1)
    else if k = 45 ∧ n = 4 then [(li 4 5,1,1),(ai 4 5,1,2)]
    else if n = 0 then origins k else []
  else []

end Board

end J2.Orbit360
