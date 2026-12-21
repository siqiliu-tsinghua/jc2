module

public import J2.ThreeNinetyOne.Eleven.SinglePrune

/-! # Truncating the reference powers between convolutions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

def shrink (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) (i : ℕ) : Expansion :=
  prune gs (Tangent.atIndex f i)

def sq (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) := shrink gs (conv f f)

def quart (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) := sq gs (sq gs f)

def sixth (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) :=
  shrink gs (conv (quart gs f) (sq gs f))

def col2 (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) (i : ℕ) :=
  acc (fun j => f j*(conv (sixth gs f) (der f) (39+(i-j))-
    (j:Expansion)*conv (sixth gs f) f (39+(i-j)))) (i+1)

def col3 (gs : List (ℕ × ℕ)) (f : ℕ → Expansion) (i : ℕ) :=
  acc (fun j => (((34+(i-j):ℕ):Expansion)-((6*j:ℕ):Expansion))*f j*
    sixth gs f (34+(i-j))) (i+1)

/-- Discard terms only at the end of a convolution. -/
def compact (gs : List (ℕ × ℕ)) (h : ℕ → Expansion) (u v z : Expansion) (i : ℕ) :=
  if i < 26 then quart gs h (23+i)
  else if i < 47 then conv (quart gs h) h (28+(i-26))
  else if i = 47 then (equations (fun j => (⟨h j⟩ : Cut gs)) ⟨u⟩ ⟨v⟩ ⟨z⟩ i).out
  else if i < 57 then
    let j := if i = 48 then 0 else i-47
    col2 gs h 1*low2 h u v z (2+j)-low2 h u v z 3*col2 gs h j
  else col3 gs h 0*low3 h u v z (4+(i-57))-low3 h u v z 3*col3 gs h (1+(i-57))

variable {fr : Scale O σ d n x gs} {r : ℕ → Expansion} {s : ℕ → K} [CharP (ResidueField O) 7]

omit [CharP (ResidueField O) 7] in
theorem clean (hr : Match (Follows fr) 49 r s) :
    Match (Follows fr) 49 (shrink gs r) s := by
  intro i hi
  rw [shrink,atIndex_eq]
  exact (hr i hi).prune

set_option maxHeartbeats 600000 in
theorem compact_ok {a b c : Expansion}
    (hr : Match (Follows fr) 49 r s) (ha : Follows fr a u) (hb : Follows fr b v)
    (hc : Follows fr c z) :
    Match (Follows fr) 65 (compact gs r a b c) (equations s u v z) := by
  have T := fr.rules
  have h₂ : Match (Follows fr) 49 (sq gs r) (conv s s) := clean (T.times hr hr)
  have h₄ : Match (Follows fr) 49 (quart gs r) (pow4 s) := clean (T.times h₂ h₂)
  have h₆ : Match (Follows fr) 49 (sixth gs r) (pow6 s) := clean (T.times h₄ h₂)
  have h₇ : Match (Follows fr) 10 (col2 gs r) (high2 s) := by
    intro i hi
    apply T.sum
    intro j hj
    exact T.mul (hr j (by omega)) (T.sub
      (T.times h₆ (T.derivative hr) _ (by omega))
      (T.mul (T.num j) (T.times h₆ hr _ (by omega))))
  have h₈ : Match (Follows fr) 9 (col3 gs r) (high3 s) := by
    intro i hi
    apply T.sum
    intro j hj
    exact T.mul (T.mul (T.sub (T.num (34+(i-j))) (T.num (6*j))) (hr j (by omega)))
      (h₆ _ (by omega))
  intro i hi
  rw [compact]
  split
  next h => rw [equations,ite_eq_left h]; exact h₄ _ (by omega)
  next hl =>
    split
    next h => rw [equations,ite_eq_right hl,ite_eq_left h]; exact T.times h₄ hr _ (by omega)
    next hl' =>
      split
      · have hm := preserve (P:=fun t : Cut gs => Follows fr t.out)
          (s:=s) (A:=u) (B:=v) (C:=z) (r:=fun j => (⟨r j⟩ : Cut gs)) (a:=⟨a⟩) (b:=⟨b⟩) (c:=⟨c⟩)
          fr.cut (fun j hj => hr j hj) ha hb hc i hi
        exact hm
      next hn =>
        rw [equations,ite_eq_right hl,ite_eq_right hl',ite_eq_right hn]
        split
        · dsimp only
          have hh := T.second (by decide) hr ha hb hc
          have hj : (if i = 48 then 0 else i-47) < 10 := by split <;> omega
          exact T.sub (T.mul (h₇ 1 (by decide)) (hh _ (by omega)))
            (T.mul (hh 3 (by decide)) (h₇ _ hj))
        have hh := T.third (by decide) hr ha hb hc
        exact T.sub (T.mul (h₈ 0 (by decide)) (hh _ (by omega)))
          (T.mul (hh 3 (by decide)) (h₈ _ (by omega)))

end Single

end J2.ThreeNinetyOne.Eleven
