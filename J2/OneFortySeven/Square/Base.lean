module

public import J2.OneFortySeven.System
public import J2.Check.Relation

/-! # Normalization of the border and angular polynomials

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace J2.OneFortySeven.Square
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def equations := system 2 1

def db0 : Book := []

def rows1 : Lines := [
  (32,0,1),
  (33,0,1),
  (36,0,1),
  (35,1,1),
  (35,2,1),
  (35,3,1)]

def facts1 : Book := [
  (157,1,[(1,1)]),
  (3469,1,[(1,1)]),
  (1553,1,[(1,1)]),
  (8941,1,[]),
  (6689,1,[]),
  (4513,1,[])]

def certs1 : List Cert := [
  (1,[(0,1,1)]),
  (1,[(1,1,1)]),
  (1,[(2,1,-1)]),
  (1,[(3,1,-1)]),
  (1,[(4,1,-1)]),
  (1,[(5,1,-1)])]

theorem ok1 : Check.stage equations db0 rows1 facts1 certs1 = true := by
  decide +kernel

def db1 : Book := facts1 ++ db0

theorem holds1 (h : Solution σ equations) : Holds σ db1 :=
  h.step (start σ) ok1

def rows2 : Lines := [
  (34,0,1)]

def facts2 : Book := [
  (5041,2,[(1,-2),(71,-1)])]

def certs2 : List Cert := [
  (1,[(0,1,-1)])]

theorem ok2 : Check.stage equations db1 rows2 facts2 certs2 = true := by
  decide +kernel

def db2 : Book := facts2 ++ db1

theorem holds2 (h : Solution σ equations) : Holds σ db2 :=
  h.step (holds1 h) ok2

def rows3 : Lines := [
  (5,29,1)]

def facts3 : Book := [
  (5231,2,[(1,7)])]

def certs3 : List Cert := [
  (1,[(0,1,1)])]

theorem ok3 : extension equations db2 0 rows3 facts3 certs3 = true := by
  decide +kernel

def db3 : Book := facts3 ++ db2

theorem holds3 (h : Solution σ equations) : Holds σ db3 :=
  h.extend (holds2 h) ok3

def rows4 : Lines := [
  (10,22,2)]

def facts4 : Book := [
  (7019,8,[(1,35)])]

def certs4 : List Cert := [
  (1,[(0,1,1)])]

theorem ok4 : extension equations db3 1 rows4 facts4 certs4 = true := by
  decide +kernel

def db4 : Book := facts4 ++ db3

theorem holds4 (h : Solution σ equations) : Holds σ db4 :=
  h.extend (holds3 h) ok4

def rows5 : Lines := [
  (15,15,8)]

def facts5 : Book := [
  (8933,16,[(1,35)])]

def certs5 : List Cert := [
  (3,[(0,1,1)])]

theorem ok5 : extension equations db4 2 rows5 facts5 certs5 = true := by
  decide +kernel

def db5 : Book := facts5 ++ db4

theorem holds5 (h : Solution σ equations) : Holds σ db5 :=
  h.extend (holds4 h) ok5

def rows6 : Lines := [
  (20,8,16)]

def facts6 : Book := [
  (10853,128,[(1,35)])]

def certs6 : List Cert := [
  (1,[(0,1,1)])]

theorem ok6 : extension equations db5 3 rows6 facts6 certs6 = true := by
  decide +kernel

def db6 : Book := facts6 ++ db5

theorem holds6 (h : Solution σ equations) : Holds σ db6 :=
  h.extend (holds5 h) ok6

def rows7 : Lines := [
  (32,1,1),
  (32,2,2),
  (32,3,2),
  (32,4,2),
  (33,1,1),
  (33,2,2),
  (33,3,2)]

def facts7 : Book := [
  (163,1,[(1,2),(71,2)]),
  (167,2,[(71,7)]),
  (173,1,[(1,-2),(71,1)]),
  (179,2,[(1,-2),(71,-1)]),
  (3491,1,[(1,7),(71,7)]),
  (3499,2,[(71,77)]),
  (3511,4,[(1,-378),(71,189)])]

def certs7 : List Cert := [
  (1,[(0,1,1)]),
  (1,[(1,1,1)]),
  (2,[(2,1,1)]),
  (1,[(3,1,1)]),
  (1,[(4,1,1)]),
  (1,[(5,1,1)]),
  (1,[(6,1,2)])]

theorem ok7 : extension equations db6 4 rows7 facts7 certs7 = true := by
  decide +kernel

def db7 : Book := facts7 ++ db6

theorem holds7 (h : Solution σ equations) : Holds σ db7 :=
  h.extend (holds6 h) ok7

def rows8 : Lines := [
  (31,12,2),
  (31,11,2),
  (42,5,2)]

def facts8 : Book := [
  (83,1,[(67,-2),(79,2),(4757,-2),(5609,2)]),
  (89,1,[(4757,-6),(5609,6)])]

def certs8 : List Cert := [
  (96,[(0,1,-21),(0,71,14),(1,1,10),(1,71,4),(2,1,20),(2,71,8)]),
  (48,[(0,1,-25),(0,71,-10),(1,1,6),(1,71,12),(2,1,12),(2,71,24)])]

theorem ok8 : extension equations db7 11 rows8 facts8 certs8 = true := by
  decide +kernel

def db8 : Book := facts8 ++ db7

theorem holds8 (h : Solution σ equations) : Holds σ db8 :=
  h.extend (holds7 h) ok8

def rows9 : Lines := [
  (31,7,1),
  (31,8,1),
  (31,9,2),
  (31,10,2)]

def facts9 : Book := [
  (401,1,[(79,-4)]),
  (409,1,[(67,2),(79,-11),(4757,2),(5609,-11)]),
  (419,2,[(4757,-6),(5609,-29)]),
  (421,2,[(67,8),(79,14),(4757,-4),(5609,-7)])]

def certs9 : List Cert := [
  (2,[(0,1,1)]),
  (2,[(1,1,1)]),
  (2,[(2,1,1)]),
  (2,[(3,1,1)])]

theorem ok9 : extension equations db8 13 rows9 facts9 certs9 = true := by
  decide +kernel

def db9 : Book := facts9 ++ db8

theorem holds9 (h : Solution σ equations) : Holds σ db9 :=
  h.extend (holds8 h) ok9

end J2.OneFortySeven.Square
