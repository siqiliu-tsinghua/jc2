module

public import J2.Orbit360.Read

/-! # Interpreting a labelled solution of the central equations -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

def row (E G U L A : Plane K) (F D : K[X]) (n k : ℕ) : K :=
  if k < 7 then entry E n k
  else if k < 14 then entry G n (k-7)
  else if k < 18 then entry U n (k-14)
  else if k < 24 then entry L n (k-18)
  else if k < 30 then entry A n (k-24)
  else if k < 36 then entry (E^2) n (k-30)
  else if k < 42 then entry (G^2) n (k-36)
  else if k = 42 then F.coeff n
  else if k = 43 then (F^2).coeff n
  else if k = 44 then D.coeff n
  else 0

def data (E G U L A : Plane K) (F D : K[X]) (J z p e : K) (t : ℕ) : K :=
  if 250 ≤ t then 0
  else if t = 45 then p
  else if t = 46 then e
  else if t = 47 then z
  else if t = 48 then J
  else row E G U L A F D (t/50) (t%50)

def wires (d : ℕ → K) := fun x => d (decode x)

theorem get_slot (d : ℕ → K) (hn : n ≤ 4) (hk : k < 50) :
    value (wires d) (slot n k) = d (50*n+k) := value_label d (by omega)

theorem get_row (hn : n ≤ 4) (hk : k < 45) :
    value (wires (data E G U L A F D J z p e)) (slot n k) = row E G U L A F D n k := by
  rw [get_slot _ hn (by omega),data]
  split_ifs <;> try omega
  congr 1 <;> omega

theorem wiring (h : Profile E G U L A J F D) (z p e : K) :
    Reads (wires (data E G U L A F D J z p e)) E G U L A F D J z p e := by
  constructor
  · intro i hn j
    rw [pi]
    split
    · rw [get_row hn (by omega),row,ite_eq_left (by omega)]
    rw [h.left _ _ (by omega)]; simp [value]
  · intro i hn j
    rw [qi]
    split
    · rw [get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_left (by omega)]
      congr 1; omega
    rw [h.right _ _ (by omega)]; simp [value]
  · intro i hn j hj
    rw [ui,get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [li,get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [ai,get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [hi,get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn j hj
    rw [bi,get_row hn (by omega),row,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro i hn
    rw [fi,get_row hn (by decide)]; rfl
  · intro i hn
    rw [si,get_row hn (by decide)]; rfl
  · intro i hn
    rw [di]
    split
    · rw [get_row hn (by decide)]; rfl
    rw [show i = 4 by omega,h.short]; simp [value]
  · rw [jac,get_slot _ (by decide) (by decide)]; rfl
  · rw [key,get_slot _ (by decide) (by decide)]; rfl
  · rw [param,get_slot _ (by decide) (by decide)]; rfl
  · rw [defect,get_slot _ (by decide) (by decide)]; rfl

end Board

end J2.Orbit360
