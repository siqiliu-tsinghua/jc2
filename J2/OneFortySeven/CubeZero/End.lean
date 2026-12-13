module

public import J2.OneFortySeven.System
public import J2.Check.Relation

/-! # The subleading angular coefficient cannot vanish

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace J2.OneFortySeven.CubeZero
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def equations := system 3 0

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
  (1289,1,[]),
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
  (357911,1,[]),
  (25411681,1,[]),
  (1804229351,1,[]),
  (128100283921,1,[]),
  (9095120158391,1,[])]

def certs2 : List Cert := [
  (-1,[(0,1,1)]),
  (-1,[(0,71,1)]),
  (-1,[(0,5041,1)]),
  (-1,[(0,357911,1)]),
  (-1,[(0,25411681,1)]),
  (-1,[(0,1804229351,1)]),
  (-1,[(0,128100283921,1)])]

theorem ok2 : Check.stage equations db1 rows2 facts2 certs2 = true := by
  decide +kernel

def db2 : Book := facts2 ++ db1

theorem holds2 (h : Solution σ equations) : Holds σ db2 :=
  h.step (holds1 h) ok2

def rows3 : Lines := [
  (4,43,1)]

def facts3 : Book := [
  (4933,1,[])]

def certs3 : List Cert := [
  (3,[(0,1,1)])]

theorem ok3 : Check.stage equations db2 rows3 facts3 certs3 = true := by
  decide +kernel

def db3 : Book := facts3 ++ db2

theorem holds3 (h : Solution σ equations) : Holds σ db3 :=
  h.step (holds2 h) ok3

def rows4 : Lines := [
  (12,29,1)]

def facts4 : Book := [
  (7823,1,[])]

def certs4 : List Cert := [
  (9,[(0,1,1)])]

theorem ok4 : Check.stage equations db3 rows4 facts4 certs4 = true := by
  decide +kernel

def db4 : Book := facts4 ++ db3

theorem holds4 (h : Solution σ equations) : Holds σ db4 :=
  h.step (holds3 h) ok4

def rows5 : Lines := [
  (20,15,1)]

def facts5 : Book := [
  (10853,1,[])]

def certs5 : List Cert := [
  (15,[(0,1,1)])]

theorem ok5 : Check.stage equations db4 rows5 facts5 certs5 = true := by
  decide +kernel

def db5 : Book := facts5 ++ db4

theorem holds5 (h : Solution σ equations) : Holds σ db5 :=
  h.step (holds4 h) ok5

def rows6 : Lines := [
  (28,1,1)]

def facts6 : Book := [
  (73,1,[])]

def certs6 : List Cert := [
  (1,[(0,1,1)])]

theorem ok6 : Check.stage equations db5 rows6 facts6 certs6 = true := by
  decide +kernel

def db6 : Book := facts6 ++ db5

theorem holds6 (h : Solution σ equations) : Holds σ db6 :=
  h.step (holds5 h) ok6

theorem impossible : Impossible K 3 0 := by
  intro σ h hn
  exact hn ((holds6 h).reduced (c := (1,[(0,1,1)])) (by decide +kernel))

end J2.OneFortySeven.CubeZero
