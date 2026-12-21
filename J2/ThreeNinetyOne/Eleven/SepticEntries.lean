module

public import J2.ThreeNinetyOne.Eleven.SepticFormProof

/-! # Consequences of the six row certificates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.LinearMod
namespace Slice
variable {x : ℕ → K}

theorem one_entry {a : ℤ} (hj : j < 14)
    (he : ∀ m : Fin 14, packed values i m = if m.val = j then a else 0) :
    obsAt x i = a*x j := by
  rw [obsAt,action,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hj)]
  · rw [he ⟨j,hj⟩,ite_eq_left rfl]
  intro l hl hne
  rw [he ⟨l,Finset.mem_range.mp hl⟩,ite_eq_right hne,Int.cast_zero,zero_mul]

theorem pair_entry {a b : ℤ} (hj : j < 14) (hk : k < 14)
    (he : ∀ m : Fin 14, packed values i m = (if m.val = j then a else 0) +
      (if m.val = k then b else 0)) :
    obsAt x i = a*x j + b*x k := by
  have hm : obsAt x i = ∑ l ∈ Finset.range 14,
      ((if l = j then a else 0:ℤ) + (if l = k then b else 0:ℤ) : ℤ) * x l := by
    rw [obsAt,action]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [he ⟨l,Finset.mem_range.mp hl⟩]
  rw [hm]
  simp [Int.cast_add,add_mul,Finset.sum_add_distrib,ite_mul,hj,hk]

theorem value3 : obsAt x 3 = x 12 := by
  simpa using (one_entry (x:=x) (i:=3) (a:=1) (j:=12)
    (by decide) (by decide +kernel))

theorem value34 : obsAt x 34 = 4*x 3 := by
  simpa using (one_entry (x:=x) (i:=34) (a:=4) (j:=3)
    (by decide) (by decide +kernel))

theorem value31 : obsAt x 31 = 4*x 0 := by
  simpa using (one_entry (x:=x) (i:=31) (a:=4) (j:=0)
    (by decide) (by decide +kernel))

theorem value32 : obsAt x 32 = 2*x 1 := by
  simpa using (one_entry (x:=x) (i:=32) (a:=2) (j:=1)
    (by decide) (by decide +kernel))

theorem value47 : obsAt x 47 = x 1 := by
  simpa using (one_entry (x:=x) (i:=47) (a:=1) (j:=1)
    (by decide) (by decide +kernel))

theorem value0 : obsAt x 0 = x 2 + 6*x 8 := by
  simpa using (pair_entry (x:=x) (i:=0) (a:=1) (j:=2) (b:=6) (k:=8)
    (by decide) (by decide) (by decide +kernel))

theorem value1 : obsAt x 1 = 3*x 3 + 4*x 9 := by
  simpa using (pair_entry (x:=x) (i:=1) (a:=3) (j:=3) (b:=4) (k:=9)
    (by decide) (by decide) (by decide +kernel))

theorem value16 : obsAt x 16 = 5*x 4 + 6*x 10 := by
  simpa using (pair_entry (x:=x) (i:=16) (a:=5) (j:=4) (b:=6) (k:=10)
    (by decide) (by decide) (by decide +kernel))

theorem value62 : obsAt x 62 = 5*x 12 := by
  simpa using (one_entry (x:=x) (i:=62) (a:=5) (j:=12)
    (by decide) (by decide +kernel))

theorem value63 : obsAt x 63 = 3*x 12 + 5*x 13 := by
  simpa using (pair_entry (x:=x) (i:=63) (a:=3) (j:=12) (b:=5) (k:=13)
    (by decide) (by decide) (by decide +kernel))

theorem value64 : obsAt x 64 = x 12 := by
  simpa using (one_entry (x:=x) (i:=64) (a:=1) (j:=12)
    (by decide) (by decide +kernel))

theorem value65 : obsAt x 65 = x 13 := by
  simpa using (one_entry (x:=x) (i:=65) (a:=1) (j:=13)
    (by decide) (by decide +kernel))

def weights (a b : K) (i : ℕ) := if i = 0 then 1 else if i = 1 then a else b

def Active (x : ℕ → K) : Prop := ∃ i < 13, x i ≠ 0

theorem Active.nonzero (hn : Active x) (ht : ∀ i < 12, x i = 0) : x 12 ≠ 0 := by
  obtain ⟨i,hi,he⟩ := hn
  by_cases h : i < 12
  · exact (he (ht i h)).elim
  have : i = 12 := by omega
  exact this ▸ he

theorem Active.avoid (hn : Active x) (ht : ∀ i < 13, x i = 0) : False := by
  obtain ⟨i,hi,he⟩ := hn
  exact he (ht i hi)

variable [CharP K 7]

theorem integral (hr : Relations x 1 a 1 b 1 1) (ht : Extra x 1 a 1 b) (hn : Active x) :
    (∀ i < 12, x i = 0) ∧ a = 0 := by
  have hs := satisfies (z:=Both.tags) (w:=weights a b) (u:=1) (v:=1) hr (fun _ => ht)
    (by simp [Both.tags,pick]) (by simp [Both.tags,pick])
    (by simp [Both.tags,pick]) (by simp [Both.tags,pick])
  have he := Both.vanish hs one_ne_zero
  have hz := hr.two 3 (by decide)
  simp [Joint.strip,Joint.spread,left,value34,value3,he 3 (by decide)] at hz
  exact ⟨he,hz.resolve_right (hn.nonzero he)⟩

theorem first_pole (hr : Relations x 0 1 1 b 1 0) (hn : Active x) :
    False := by
  have hs := satisfies (z:=LeftPole.tags) (w:=weights (0:K) b) (u:=1) (v:=0) hr
    (by simp [LeftPole.tags]) (by simp [LeftPole.tags,pick])
    (by simp [LeftPole.tags,pick,weights]) (by simp [LeftPole.tags,pick,weights])
    (by simp [LeftPole.tags,pick,weights])
  exact hn.avoid (LeftPole.vanish hs one_ne_zero)

theorem second_pole (hr : Relations x 1 a 0 1 0 1) (ha : a ≠ 0) (hn : Active x) :
    False := by
  have hs := satisfies (z:=RightPole.tags) (w:=weights (a:K) 0) (u:=0) (v:=1) hr
    (by simp [RightPole.tags]) (by simp [RightPole.tags,pick,weights])
    (by simp [RightPole.tags,pick,weights]) (by simp [RightPole.tags,pick])
    (by simp [RightPole.tags,pick,weights])
  exact hn.avoid (RightPole.vanish hs one_ne_zero ha)

theorem second_zero (hr : Relations x 1 0 0 1 0 1) :
    ∀ i < 12, x i = 0 := by
  have hs := satisfies (z:=RightZero.tags) (w:=weights (0:K) 0) (u:=0) (v:=1) hr
    (by simp [RightZero.tags]) (by simp [RightZero.tags,pick,weights])
    (by simp [RightZero.tags,pick]) (by simp [RightZero.tags,pick])
    (by simp [RightZero.tags,pick,weights])
  exact RightZero.vanish hs one_ne_zero

theorem polar (hr : Relations x 0 1 0 1 a b) (hb : b ≠ 0) (hn : Active x) :
    False := by
  have hs := satisfies (z:=Poles.tags) (w:=weights (a:K) b) (u:=a) (v:=b) hr
    (by simp [Poles.tags]) (by simp [Poles.tags,pick])
    (by simp [Poles.tags,pick,weights]) (by simp [Poles.tags,pick])
    (by simp [Poles.tags,pick,weights])
  exact hn.avoid (Poles.vanish hs one_ne_zero hb)

theorem polar_zero (hr : Relations x 0 1 0 1 1 0) (hn : Active x) :
    False := by
  have hs := satisfies (z:=PolesZero.tags) (w:=weights (0:K) 0) (u:=1) (v:=0) hr
    (by simp [PolesZero.tags]) (by simp [PolesZero.tags,pick])
    (by simp [PolesZero.tags,pick,weights]) (by simp [PolesZero.tags,pick])
    (by simp [PolesZero.tags,pick,weights])
  exact hn.avoid (PolesZero.vanish hs one_ne_zero)

theorem double_pole (hr : Relations x 0 1 0 1 a b) (hab : a ≠ 0 ∨ b ≠ 0) (hn : Active x) :
    False := by
  by_cases hb : b = 0
  · subst b
    have ha := hab.resolve_right (not_not.mpr rfl)
    refine polar_zero ⟨hr.two,hr.three,?_⟩ hn
    intro i hi
    have hj := hr.six i hi
    apply mul_left_cancel₀ ha
    convert hj using 1 <;> ring
  exact polar hr hb hn

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
