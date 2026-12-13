module

public import J2.OneFortySeven.System
public import J2.Check.Relation

/-! # Normalization of the border and angular polynomials

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace J2.OneFortySeven.Cube
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def equations := system 3 1

def db0 : Book := []

def rows1 : Lines := [
  (32,0,1),
  (33,0,1),
  (36,0,1),
  (35,1,1),
  (35,2,1)]

def facts1 : Book := [
  (193,1,[(1,1)]),
  (3533,1,[(1,1)]),
  (1289,1,[(1,1)]),
  (7829,1,[]),
  (4561,1,[])]

def certs1 : List Cert := [
  (1,[(0,1,1)]),
  (1,[(1,1,1)]),
  (1,[(2,1,-1)]),
  (1,[(3,1,-1)]),
  (1,[(4,1,-1)])]

theorem ok1 : Check.stage equations db0 rows1 facts1 certs1 = true := by
  decide +kernel

def db1 : Book := facts1 ++ db0

theorem holds1 (h : Solution σ equations) : Holds σ db1 :=
  h.step (start σ) ok1

def rows2 : Lines := [
  (34,0,1)]

def facts2 : Book := [
  (71,1,[]),
  (5041,1,[]),
  (357911,1,[])]

def certs2 : List Cert := [
  (-1,[(0,1,1)]),
  (-1,[(0,71,1)]),
  (-1,[(0,5041,1)])]

theorem ok2 : Check.stage equations db1 rows2 facts2 certs2 = true := by
  decide +kernel

def db2 : Book := facts2 ++ db1

theorem holds2 (h : Solution σ equations) : Holds σ db2 :=
  h.step (holds1 h) ok2

def rows3 : Lines := [
  (4,43,1)]

def facts3 : Book := [
  (4933,3,[(1,7)])]

def certs3 : List Cert := [
  (1,[(0,1,1)])]

theorem ok3 : Check.stage equations db2 rows3 facts3 certs3 = true := by
  decide +kernel

def db3 : Book := facts3 ++ db2

theorem holds3 (h : Solution σ equations) : Holds σ db3 :=
  h.step (holds2 h) ok3

def rows4 : Lines := [
  (8,36,3)]

def facts4 : Book := [
  (6329,9,[(1,14),(2551,21)])]

def certs4 : List Cert := [
  (2,[(0,1,1)])]

theorem ok4 : Check.stage equations db3 rows4 facts4 certs4 = true := by
  decide +kernel

def db4 : Book := facts4 ++ db3

theorem holds4 (h : Solution σ equations) : Holds σ db4 :=
  h.step (holds3 h) ok4

def rows5 : Lines := [
  (12,29,9)]

def facts5 : Book := [
  (7823,81,[(1,14),(2551,252)])]

def certs5 : List Cert := [
  (1,[(0,1,1)])]

theorem ok5 : Check.stage equations db4 rows5 facts5 certs5 = true := by
  decide +kernel

def db5 : Book := facts5 ++ db4

theorem holds5 (h : Solution σ equations) : Holds σ db5 :=
  h.step (holds4 h) ok5

def rows6 : Lines := [
  (16,22,81)]

def facts6 : Book := [
  (9323,243,[(1,-7),(2551,126),(6507601,378)])]

def certs6 : List Cert := [
  (4,[(0,1,1)])]

theorem ok6 : Check.stage equations db5 rows6 facts6 certs6 = true := by
  decide +kernel

def db6 : Book := facts6 ++ db5

theorem holds6 (h : Solution σ equations) : Holds σ db6 :=
  h.step (holds5 h) ok6

def rows7 : Lines := [
  (20,15,243)]

def facts7 : Book := [
  (10853,729,[(1,7),(2551,-84),(6507601,378)])]

def certs7 : List Cert := [
  (5,[(0,1,1)])]

theorem ok7 : Check.stage equations db6 rows7 facts7 certs7 = true := by
  decide +kernel

def db7 : Book := facts7 ++ db6

theorem holds7 (h : Solution σ equations) : Holds σ db7 :=
  h.step (holds6 h) ok7

def rows8 : Lines := [
  (24,8,729)]

def facts8 : Book := [
  (16600890151,162,[(1,4),(2551,-45),(6507601,162)])]

def certs8 : List Cert := [
  (14,[(0,1,-1)])]

theorem ok8 : Check.stage equations db7 rows8 facts8 certs8 = true := by
  decide +kernel

def db8 : Book := facts8 ++ db7

theorem holds8 (h : Solution σ equations) : Holds σ db8 :=
  h.step (holds7 h) ok8

def rows9 : Lines := [
  (32,1,1),
  (32,2,1),
  (32,3,1),
  (33,1,1),
  (33,2,1),
  (33,3,1)]

def facts9 : Book := [
  (197,1,[(1,3)]),
  (199,1,[(1,3)]),
  (211,1,[(1,1)]),
  (3539,1,[(1,7)]),
  (3541,1,[(1,21)]),
  (3547,1,[(1,35)])]

def certs9 : List Cert := [
  (1,[(0,1,1)]),
  (1,[(1,1,1)]),
  (1,[(2,1,1)]),
  (1,[(3,1,1)]),
  (1,[(4,1,1)]),
  (1,[(5,1,1)])]

theorem ok9 : extension equations db8 0 rows9 facts9 certs9 = true := by
  decide +kernel

def db9 : Book := facts9 ++ db8

theorem holds9 (h : Solution σ equations) : Holds σ db9 :=
  h.extend (holds8 h) ok9

def rows10 : Lines := [
  (31,18,1),
  (31,17,1),
  (45,8,1)]

def facts10 : Book := [
  (83,2,[(67,9),(79,-6)]),
  (89,2,[(67,27),(79,-18)]),
  (461,1,[(67,-9)])]

def certs10 : List Cert := [
  (3,[(0,1,-2),(1,1,1),(2,1,3)]),
  (3,[(0,1,-8),(1,1,3),(2,1,9)]),
  (1,[(2,1,-1)])]

theorem ok10 : extension equations db9 6 rows10 facts10 certs10 = true := by
  decide +kernel

def db10 : Book := facts10 ++ db9

theorem holds10 (h : Solution σ equations) : Holds σ db10 :=
  h.extend (holds9 h) ok10

def rows11 : Lines := [
  (31,14,1),
  (31,15,2),
  (31,16,2)]

def facts11 : Book := [
  (443,1,[(79,-5)]),
  (449,1,[(67,-9),(79,-10)]),
  (457,1,[(67,-18),(79,-5)])]

def certs11 : List Cert := [
  (3,[(0,1,1)]),
  (6,[(1,1,1)]),
  (6,[(2,1,1)])]

theorem ok11 : extension equations db10 9 rows11 facts11 certs11 = true := by
  decide +kernel

def db11 : Book := facts11 ++ db10

theorem holds11 (h : Solution σ equations) : Holds σ db11 :=
  h.extend (holds10 h) ok11

end J2.OneFortySeven.Cube
