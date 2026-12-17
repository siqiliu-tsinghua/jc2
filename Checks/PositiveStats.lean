module

meta import J2.GD.Sieve

/-! Exploratory statistics. Only theorems checked by the kernel enter the main proof. -/

open J2 Sieve

meta def positiveStats (lo hi : ℕ) := Id.run do
  let cases := gdCases lo hi
  let supports := cases.flatMap Candidate.positive
  let filtered := cases.filter (fun w => !w.positive.isEmpty)
  let unique := filtered.filter (fun w => w.positive.length == 1)
  let reverse := filtered.flatMap Candidate.reverse
  return (lo,hi,cases.length,filtered.length,unique.length,supports.length,reverse.length)

#eval positiveStats 1 139
#eval positiveStats 140 150
#eval positiveStats 151 200
#eval positiveStats 201 250
#eval positiveStats 251 300
#eval positiveStats 301 350
#eval positiveStats 351 400
#eval positiveStats 401 404
