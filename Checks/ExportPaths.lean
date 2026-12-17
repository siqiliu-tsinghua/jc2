module

import J2.Path.Sieve
-- The interpreter needs the imported code when invoked with lean --run.
meta import J2.Path.Sieve

/-! Emit one line per possible pair of integer profiles. This is a diagnostic, not proof input. -/

open J2 Sieve

def exportPaths (lo hi : ℕ) : IO Unit := do
  for t in closedTracks lo hi do
    let x := t.candidate
    let e := x.shape.edge
    let r := x.shape.r
    let s := x.shape.s
    let marks := t.marks
    for (p,l) in x.corners do
      let data := [r*x.g,s*x.g,e.M,e.B,p,e.B-e.v*l.sum,e.u,e.v,e.D,e.c,(e.M-e.B)/e.D,l.sum]
      let row := [t.route.endpoint,t.height]
      let side := t.route.sides.map fun (z,m) => ([z.M,z.B,z.u,z.v,z.step],m.reverse)
      let rev := marks.map fun m => ([m.p,m.k,m.e],m.orders.reverse)
      IO.println s!"{data}|{l.reverse}|{row}|{t.horizontal.reverse}|{t.route.step}|{side}|{rev}|{e.k}"

public def main : IO Unit := do
  exportPaths 1 200
  exportPaths 201 250
  exportPaths 251 300
  exportPaths 301 350
  exportPaths 351 404
