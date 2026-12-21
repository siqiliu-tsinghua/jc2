module

public import J2.ThreeNinetyOne.Eleven.TangentRows

/-! # Compatibility of the coefficient equations with both specializations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
  [NatCast S] [Add S] [Sub S] [Mul S]

/-- The same coefficient formulas can be used over the field, in the residue
field and for the comparison of the two small parameters. -/
structure Rules (P : R → S → Prop) : Prop where
  num (i : ℕ) : P i i
  add {a b : R} {c d : S} : P a c → P b d → P (a+b) (c+d)
  sub {a b : R} {c d : S} : P a c → P b d → P (a-b) (c-d)
  mul {a b : R} {c d : S} : P a c → P b d → P (a*b) (c*d)

def Match (P : R → S → Prop) (n : ℕ) (f : ℕ → R) (g : ℕ → S) :=
  ∀ i < n, P (f i) (g i)

namespace Rules

variable {P : R → S → Prop} {r l : ℕ → R} {s o : ℕ → S}
  {a b c d e : R} {A B C D E : S} (T : Rules P)

include T

theorem sum (hr : Match P n r s) : P (acc r n) (acc s n) := by
  induction n with
  | zero => exact T.num 0
  | succ i ih =>
    rw [acc,acc]
    exact T.add (ih fun j hj => hr j (by omega)) (hr i (by omega))

theorem times (hr : Match P n r s) (hl : Match P n l o) :
    Match P n (conv r l) (conv s o) := by
  intro i hi
  apply T.sum
  intro j hj
  simpa only [atIndex_eq] using T.mul (hr j (by omega)) (hl (i-j) (by omega))

theorem derivative (hr : Match P n r s) : Match P n (der r) (der s) :=
  fun i hi => T.mul (T.num i) (hr i hi)

theorem shift (k : ℕ) (hr : Match P n r s) : Match P n (back k r) (back k s) := by
  intro i hi
  unfold back
  split
  · exact hr _ (by omega)
  · exact T.num 0

theorem drift (k : ℕ) (hr : Match P n r s) (ha : P a A) (hb : P b B) :
    Match P n (move k a b r) (move k A B s) := by
  intro i hi
  exact T.add (T.mul (T.mul (T.sub (T.num _) (T.num 48)) ha) (hr i hi))
    (T.mul (T.mul (T.sub (T.num _) (T.num 56)) hb) (T.shift 1 hr i hi))

theorem strip (m k j : ℕ) (hj : j < n) (hr : Match P n r s) (hl : Match P n l o) :
    Match P n (peel r m k j l) (peel s m k j o) := by
  intro i hi
  exact T.sub (T.mul (T.num (k+j)) (hl i hi))
    (T.mul (T.mul (hl _ hj) (T.sub (T.num _) (T.num _))) (T.shift j hr i hi))

theorem second (hn : 1 < n) (hr : Match P n r s) (ha : P a A) (hb : P b B) (hc : P c C) :
    Match P n (low2 r a b c) (low2 s A B C) := by
  apply T.strip 7 37 1 hn hr
  apply T.strip 7 37 0 (by omega) hr
  intro i hi
  exact T.sub (T.mul (T.mul (T.mul (T.num 2) hc) (T.sub (T.num i) (T.num 7)))
    (T.shift 2 hr i hi)) (T.drift 0 (T.drift 1 hr ha hb) ha hb i hi)

theorem third (hn : 2 < n) (hr : Match P n r s) (ha : P a A) (hb : P b B) (hc : P c C) :
    Match P n (low3 r a b c) (low3 s A B C) := by
  apply T.strip 6 31 2 hn hr
  apply T.strip 6 31 1 (by omega) hr
  apply T.strip 6 31 0 (by omega) hr
  intro i hi
  have hl := T.drift 0 (T.drift 1 hr ha hb) ha hb
  exact T.mul (T.num 6) (T.sub (T.sub (T.sub (T.sub (T.drift 0 hl ha hb i hi)
    (T.mul (T.mul (T.num 5) ha) (hl i hi))) (T.mul (T.mul (T.num 4) hb) (T.shift 1 hl i hi)))
    (T.mul (T.mul (T.mul (T.num 12) ha) hc) (T.shift 2 hr i hi)))
    (T.mul (T.mul (T.mul (T.mul (T.num 24) hb) hc) (T.sub (T.num i) (T.num 8)))
      (T.shift 3 hr i hi)))

theorem fourth (hr : Match P n r s) : Match P n (pow4 r) (pow4 s) :=
  T.times (T.times hr hr) (T.times hr hr)

theorem sixth (hr : Match P n r s) : Match P n (pow6 r) (pow6 s) :=
  T.times (T.fourth hr) (T.times hr hr)

theorem far2 (hr : Match P 49 r s) : Match P 10 (high2 r) (high2 s) := by
  intro i hi
  apply T.sum
  intro j hj
  exact T.mul (hr j (by omega)) (T.sub
    (T.times (T.sixth hr) (T.derivative hr) (39+(i-j)) (by omega))
    (T.mul (T.num j) (T.times (T.sixth hr) hr _ (by omega))))

theorem far3 (hr : Match P 49 r s) : Match P 9 (high3 r) (high3 s) := by
  intro i hi
  apply T.sum
  intro j hj
  exact T.mul (T.mul (T.sub (T.num (34+(i-j))) (T.num (6*j))) (hr j (by omega)))
    (T.sixth hr _ (by omega))

theorem recursion (k : ℕ) (hr : Match P n r s) (ha : P a A) (hb : P b B) :
    Match P n (meanAux r a b k) (meanAux s A B k) := by
  induction k with
  | zero => exact fun _ _ => T.num 0
  | succ k ih =>
    intro i hi
    rw [meanAux,meanAux]
    refine T.sub (T.sub (T.num 0) (T.drift 1 hr ha hb i hi)) (T.sum ?_)
    intro j hj
    simpa only [atIndex_eq] using T.mul (hr (i-j) (by omega)) (ih j (by omega))

theorem mean (hr : Match P 49 r s) (ha : P a A) (hb : P b B) (hc : P c C) :
    P (meanSlot r a b c) (meanSlot s A B C) := by
  have ht := T.recursion 6 hr ha hb
  have hf : Match P 49
      (fun i => conv (meanAux r a b 6) (meanAux r a b 6) i - (if i = 2 then c else ((0:ℕ):R)))
      (fun i => conv (meanAux s A B 6) (meanAux s A B 6) i - (if i = 2 then C else ((0:ℕ):S))) := by
    intro i hi
    refine T.sub (T.times ht ht i hi) ?_
    split
    · exact hc
    · exact T.num 0
  unfold meanSlot
  apply T.times (T.times ht (T.times (T.times hf hf) hf)) _ 5 (by decide)
  exact fun i hi => T.sub (hf i hi) (T.derivative hf i hi)

theorem all_rows (hr : Match P 49 r s) (ha : P a A) (hb : P b B) (hc : P c C)
    (hd : P d D) (he : P e E) :
    Match P 67 (rows r a b c d e) (rows s A B C D E) := by
  intro i hi
  unfold rows
  split
  · exact T.fourth hr _ (by omega)
  split
  · exact T.times (T.fourth hr) hr _ (by omega)
  split
  · exact T.mean hr ha hb hc
  split
  · exact T.sub (T.second (by decide) hr ha hb hc _ (by omega))
      (T.mul (T.mul hd (T.num _)) (T.far2 hr _ (by omega)))
  exact T.sub (T.mul he (T.third (by decide) hr ha hb hc _ (by omega)))
    (T.mul (T.num _) (T.far3 hr _ (by omega)))

end Rules

theorem Frame.rules [CharP (ResidueField O) 7] {x : ℕ → ResidueField O}
    (fr : Frame O p q d n x) : Rules (Tracks fr) :=
  ⟨fr.num,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

theorem residue_rules (O : ValuationSubring K) : Rules (Red O) :=
  ⟨Red.nat O,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

end Tangent

end J2.ThreeNinetyOne.Eleven
