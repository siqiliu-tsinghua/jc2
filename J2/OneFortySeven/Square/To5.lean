module

public import J2.OneFortySeven.Square.Base

/-! # Weighted equations through order 5

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace J2.OneFortySeven.Square
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def rows10 : Lines := [
  (8,25,2),
  (13,18,8),
  (18,11,16),
  (23,4,128)]

def facts10 : Book := [
  (953,1,[]),
  (10069,1,[]),
  (8191,1,[]),
  (6301,1,[])]

def certs10 : List Cert := [
  (140,[(3,1,1)]),
  (1920,[(0,1,160),(1,1,20),(2,1,20),(3,1,-33)]),
  (320,[(0,1,80),(1,1,10),(3,1,-9)]),
  (80,[(0,1,20),(3,1,-1)])]

theorem ok10 : extension equations db9 17 rows10 facts10 certs10 = true := by
  decide +kernel

def db10 : Book := facts10 ++ db9

theorem holds10 (h : Solution σ equations) : Holds σ db10 :=
  h.extend (holds9 h) ok10

def rows11 : Lines := [
  (1,35,1),
  (11,21,8),
  (16,14,16),
  (21,7,128)]

def facts11 : Book := [
  (9319,32,[(79,-245)]),
  (7459,8,[(79,-245)]),
  (5581,4,[(79,-147)]),
  (3803,1,[(79,-14)])]

def certs11 : List Cert := [
  (4,[(3,1,-1)]),
  (12,[(2,1,-2),(3,1,-1)]),
  (60,[(1,1,-6),(2,1,-2),(3,1,-1)]),
  (2,[(0,1,-1)])]

theorem ok11 : extension equations db10 21 rows11 facts11 certs11 = true := by
  decide +kernel

def db11 : Book := facts11 ++ db10

theorem holds11 (h : Solution σ equations) : Holds σ db11 :=
  h.extend (holds10 h) ok11

def rows12 : Lines := [
  (4,31,1),
  (14,17,8),
  (19,10,32),
  (24,3,128)]

def facts12 : Book := [
  (1249,1,[]),
  (10453,1,[]),
  (8597,1,[]),
  (4889,1,[])]

def certs12 : List Cert := [
  (105,[(3,1,1)]),
  (384,[(1,1,12),(2,1,3),(3,1,-28)]),
  (48,[(1,1,3),(3,1,-5)]),
  (30,[(0,1,-15),(3,1,1)])]

theorem ok12 : extension equations db11 25 rows12 facts12 certs12 = true := by
  decide +kernel

def db12 : Book := facts12 ++ db11

theorem holds12 (h : Solution σ equations) : Holds σ db12 :=
  h.extend (holds11 h) ok12

def rows13 : Lines := [
  (2,34,1),
  (7,27,4),
  (17,13,32),
  (22,6,128)]

def facts13 : Book := [
  (661,7,[(4153,2),(6241,-140)]),
  (9679,32,[(4153,15),(6241,-1050)]),
  (7793,48,[(4153,95),(6241,-4200)]),
  (5927,2,[(4153,5),(6241,-105)])]

def certs13 : List Cert := [
  (2,[(0,1,1)]),
  (4,[(0,1,15),(3,1,-1)]),
  (4,[(0,1,95),(2,1,-2),(3,1,-1)]),
  (4,[(0,1,12),(1,1,-1)])]

theorem ok13 : extension equations db12 29 rows13 facts13 certs13 = true := by
  decide +kernel

def db13 : Book := facts13 ++ db12

theorem holds13 (h : Solution σ equations) : Holds σ db13 :=
  h.extend (holds12 h) ok13

def rows14 : Lines := [
  (5,30,14),
  (10,23,56),
  (20,9,896),
  (25,2,128)]

def facts14 : Book := [
  (1559,1,[]),
  (10859,128,[(1,-315),(71,-315)]),
  (7027,8,[(1,105),(71,105)]),
  (5233,2,[(1,35),(71,35)])]

def certs14 : List Cert := [
  (70,[(3,1,1)]),
  (14,[(2,1,1),(3,1,-140)]),
  (14,[(0,1,6),(1,1,-1),(3,1,14)]),
  (140,[(0,1,-5),(3,1,14)])]

theorem ok14 : extension equations db13 33 rows14 facts14 certs14 = true := by
  decide +kernel

def db14 : Book := facts14 ++ db13

theorem holds14 (h : Solution σ equations) : Holds σ db14 :=
  h.extend (holds13 h) ok14

end J2.OneFortySeven.Square
