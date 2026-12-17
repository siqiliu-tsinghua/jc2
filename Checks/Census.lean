module

meta import J2.Path.Sieve
meta import J2.Path.Axis

/-! Diagnostic counts with the 16 entries used in the manuscript. A second
choice of heavy point or a different chain with the same final step does
not introduce another reverse mark. Actual inclusion is proved by
`J2.MinBad.routed` independently of this diagnostic. -/

open J2 Sieve

meta def census (lo hi : ℕ) := Id.run do
  let mut profiles : Std.HashSet (List ℕ × List ℕ × List ℕ) := ∅
  let mut marks : Std.HashSet ((List ℕ × List ℕ × List ℕ) × List ℕ) := ∅
  let mut axisProfiles := profiles
  let mut axisMarks := marks
  for t in closedTracks lo hi do
    let x := t.candidate
    let e := x.shape.edge
    let r := x.shape.r
    let s := x.shape.s
    for (p,l) in x.corners do
      let key := ([r*x.g,s*x.g,e.M,e.B,p,e.B-e.v*l.sum,e.u,e.v,e.D,e.c,
        (e.M-e.B)/e.D,l.sum,t.route.endpoint,t.height],l,t.horizontal)
      profiles := profiles.insert key
      for m in t.marks do
        let item := (key,t.route.step::m.p::m.k::m.e::m.orders)
        marks := marks.insert item
        if m.axisTest t.route.step then
          axisProfiles := axisProfiles.insert key
          axisMarks := axisMarks.insert item
  return (lo,hi,profiles.size,marks.size,axisProfiles.size,axisMarks.size)

#eval census 1 63
#eval census 64 100
#eval census 101 200
#eval census 201 250
#eval census 251 300
#eval census 301 350
#eval census 351 400
#eval census 401 404
