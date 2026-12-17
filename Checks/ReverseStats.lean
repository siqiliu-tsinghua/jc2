module

meta import J2.Opposite.Sieve

/-! Exploratory counts only. No result of this file is imported by a proof. -/

open J2 Sieve

meta def reverseStats (lo hi : ℕ) := Id.run do
  let cases := rigidCases lo hi
  let rects := cases.flatMap Candidate.heights
  let before := cases.flatMap Candidate.reverseBefore
  let integer := before.filter (fun q => q.2.integer)
  let after := integer.filter (fun q => q.2.count)
  let withHeight := cases.filter (fun w => !w.heights.isEmpty)
  let keep := cases.filter (fun w => !w.reverse.isEmpty)
  return (lo,hi,cases.length,withHeight.length,rects.length,before.length,
    integer.length,after.length,keep.length)

#eval reverseStats 1 139
#eval reverseStats 140 150
#eval reverseStats 151 200
#eval reverseStats 201 250
#eval reverseStats 251 300
#eval reverseStats 301 350
#eval reverseStats 351 400
#eval reverseStats 401 404
