module

meta import J2.Path.Registration

/-! Exploratory counts. The actual coverage proof is independent of these numbers. -/

open J2 Sieve

meta def pathStats (lo hi : ℕ) := Id.run do
  let cases := cornerCases lo hi
  let table := cases.flatMap Candidate.tracks
  let closed := table.filter (fun x => x.closed table)
  let distinct := (closed.map Track.candidate).eraseDups
  let marks := closed.flatMap Track.marks
  let full := closed.map fun x => x.candidate.corners.length
  return (lo,hi,cases.length,table.length,closed.length,distinct.length,marks.length,full.sum)

#eval pathStats 1 143
#eval pathStats 144 200
#eval pathStats 201 250
#eval pathStats 251 300
#eval pathStats 301 350
#eval pathStats 351 404
