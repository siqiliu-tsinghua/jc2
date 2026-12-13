module

public import J2.OneFortySeven.System
public import J2.Check.Relation

/-! # The subleading angular coefficient cannot vanish

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace J2.OneFortySeven.SquareZero
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def equations := system 2 0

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
  (1553,1,[]),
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
  (25,1,1)]

def facts2 : Book := [
  (73,1,[])]

def certs2 : List Cert := [
  (1,[(0,1,1)])]

theorem ok2 : Check.stage equations db1 rows2 facts2 certs2 = true := by
  decide +kernel

def db2 : Book := facts2 ++ db1

theorem holds2 (h : Solution σ equations) : Holds σ db2 :=
  h.step (holds1 h) ok2

theorem impossible : Impossible K 2 0 := by
  intro σ h hn
  exact hn ((holds2 h).reduced (c := (1,[(0,1,1)])) (by decide +kernel))

end J2.OneFortySeven.SquareZero
