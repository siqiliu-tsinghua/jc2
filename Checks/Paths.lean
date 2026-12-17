module

import J2.OneFortyFour.Table

/-!
The old records for 201–400 kept some undecided position equations.
The 34 marks removed by the first path comparison reduce to ten reverse
profiles. Check the reason for each exclusion directly against the tests
needed for a real reverse edge. No imported table is used in the proof.
-/
open J2 Opposite

def differences : List (ℕ × ℕ × ℕ × Label) := [
  (42,15,3,⟨4,11,3,3,[3]⟩),
  (51,18,3,⟨5,14,3,3,[3]⟩),
  (48,18,3,⟨2,5,6,0,[3,3,3]⟩),
  (75,27,3,⟨3,8,9,0,[3,3,3]⟩),
  (84,30,3,⟨3,8,12,3,[3,3,3]⟩),
  (90,20,5,⟨1,4,10,5,[5,5,5]⟩),
  (92,24,4,⟨2,7,16,0,[4,4,4]⟩),
  (96,36,6,⟨2,5,12,0,[6,6,6]⟩),
  (108,12,3,⟨1,8,12,3,[3,3,3]⟩),
  (108,18,3,⟨2,11,18,0,[3,3,3]⟩)]

example : (differences.take 2).all (fun (_,_,_,l) => decide (l.w < l.p)) := by decide +kernel

example : (differences.drop 2).all (fun (_,_,_,l) => !l.integer) := by decide +kernel

example : differences.all (fun (A,b,d,l) => decide (l.w+b*l.k=A*l.p) &&
    decide (l ∉ labels A b d 1)) := by decide +kernel

-- The last of the 74 early configurations has no admissible reverse label.
example : labels 42 21 7 1 = [] := by decide +kernel

#print axioms J2.Sieve.to146

-- The character at zero cannot supply a nonexistent pole.
example : [Label.mk 1 4 10 0 [5,5,5,5], ⟨1,8,12,0,[3,3,3,3]⟩].all
    (fun l => !l.occupied) := by decide +kernel

-- The integer part of a nonintegral exponent cannot feed the denominator.
def deficient : List Label := [
  ⟨1,3,16,0,[12,8,4,4]⟩, ⟨1,3,16,4,[12,8,4]⟩,
  ⟨1,3,16,8,[12,4,4]⟩, ⟨1,3,16,12,[8,4,4]⟩,
  ⟨1,2,10,0,[15,10,5,5]⟩, ⟨1,2,10,5,[15,10,5]⟩,
  ⟨1,2,10,10,[15,5,5]⟩, ⟨1,2,10,15,[10,5,5]⟩,
  ⟨2,5,18,6,[9,3]⟩]

example : deficient.all (fun l => l.count && !l.reduced) := by decide +kernel

example : Cluster.live 2 3 12 2 2 0 1 30 = [] := by decide +kernel

example : Cluster.live 2 3 10 4 2 0 1 6 = [⟨1,2,14,7,0,[3]⟩] := by decide +kernel
