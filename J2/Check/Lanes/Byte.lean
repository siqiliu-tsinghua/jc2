module

public import J2.Check.Lanes.Bezout
public import J2.Check.Projective

/-! # Power and unit certificates for moduli up to 256 -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

/-- Pack the two selected labels in every row before checking a combination. -/
def pack (p x y : ℕ) (fs : List Check.Sum) := fs.map (gather p x y)

def bytePower (p x y : ℕ) (fs : List Check.Sum) (m k : ℕ) (cs : List Codes) :=
  vanish p (merge (gather p x y [(m^k,1)]) (combination (pack p x y fs) cs))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y m k : ℕ}
    {fs : List Check.Sum} {cs : List Codes} [CharP K p]

theorem pack_zero (h : Zeroes σ fs) (hp : 0 < p) (x y : ℕ) :
    ∀ f ∈ pack p x y fs, Means σ (value σ x) (value σ y) f 0 := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  simpa only [h g hg] using gather_ok σ hp x y g

theorem byte_zero (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 256)
    (he : bytePower p x y fs m k cs = true) : value σ m = 0 := by
  have ht := (gather_ok σ hp x y [(m^k,1)]).add (combination_ok (pack_zero h hp x y) cs)
  have hv := ht.zero_byte hq he
  simp only [Check.eval,Int.cast_one,one_mul,add_zero,Check.value_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

theorem byte_false (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 256)
    (he : bezout p (pack p x y fs) cs = true) : False :=
  bezout_false hq (pack_zero h hp x y) he

/-- A standalone part of a large combination, usable in a later certificate. -/
def bytePart (p x y : ℕ) (fs : List Check.Sum) (q : Check.Sum) (cs : List Codes) :=
  vanish p (merge (gather p x y (times (1,-1) q)) (combination (pack p x y fs) cs))

theorem part_zero {q : Check.Sum} (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 256)
    (he : bytePart p x y fs q cs = true) : eval σ q = 0 := by
  have ht := (gather_ok σ hp x y (times (1,-1) q)).add (combination_ok (pack_zero h hp x y) cs)
  have hv := ht.zero_byte hq he
  simpa [eval_times,value_one] using hv

end J2.Check.Lanes
