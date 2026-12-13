import J2.Path.Later
import J2.OneNinetyTwo.Last

/-! Diagnostic only. The inputs are the last track of OneNinetyTwo.reduce
and the same filtered lists as in Sieve.remaining_complete. -/

open J2 Sieve

def countRemaining (table : List Track) := Id.run do
  let mut degrees : Std.HashSet ℕ := ∅
  let mut pairs : Std.HashSet (ℕ × ℕ) := ∅
  let mut branches : Std.HashSet (List ℕ) := ∅
  let mut profiles : Std.HashSet (List ℕ × List ℕ × List ℕ) := ∅
  let mut marks : Std.HashSet ((List ℕ × List ℕ × List ℕ) × List ℕ) := ∅
  for t in table do
    let x := t.candidate
    let e := x.shape.edge
    let a := x.shape.r*x.g
    let b := x.shape.s*x.g
    degrees := degrees.insert b
    pairs := pairs.insert (a,b)
    branches := branches.insert [a,b,e.M,e.B,e.u,e.v,e.D,e.c,e.k]
    let survivors := t.axisMarks
    for (p,l) in x.corners do
      let key := ([a,b,e.M,e.B,p,e.B-e.v*l.sum,e.u,e.v,e.D,e.c,
        (e.M-e.B)/e.D,l.sum,t.route.endpoint,t.height],l,t.horizontal)
      profiles := profiles.insert key
      for m in survivors do
        marks := marks.insert (key,t.route.step::m.p::m.k::m.e::m.orders)
  return [degrees.size,pairs.size,branches.size,table.eraseDups.length,profiles.size,marks.size]

def main : IO Unit := do
  IO.println "range  (degrees, pairs, branches, tracks, profiles, marks)"
  IO.println s!"192–195  {countRemaining [OneNinetyTwo.lastTrack]}"
  for (lo,hi) in [(196,200),(201,250),(251,300),(301,350),(351,400),(401,404)] do
    IO.println s!"{lo}–{hi}  {countRemaining (remaining lo hi)}"
