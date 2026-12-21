module

public import J2.ThreeNinetyOne.Eleven.SingleDigits

/-! # Reading just the surviving digits at a valuation scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box
namespace Wide

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

variable {L : Layout} {r : Code} {l : List ℕ}

/-- The indices omitted from the list give zero even after scaling. -/
structure Window (O : ValuationSubring K) (σ : ℕ → K) (d : K)
    (L : Layout) (l : List ℕ) : Prop where
  unique : l.Nodup
  inside : ∀ i ∈ l, i < L.cut
  drop : ∀ i ∉ l, Red O (d*Check.value σ (L.label i)) 0

def read (L : Layout) (r : Code) (l : List ℕ) : Check.Sum :=
  l.map fun i => (L.label i,(digit r i:ℤ))

theorem eval_read (σ : ℕ → K) (L : Layout) (r : Code) (l : List ℕ) :
    Check.eval σ (read L r l) =
      (l.map fun i => (digit r i:K)*Check.value σ (L.label i)).sum := by
  induction l with
  | nil => simp [read,Check.eval]
  | cons i l ih =>
    rw [read,List.map_cons,Check.eval,Int.cast_natCast,List.map_cons,List.sum_cons]
    exact congrArg (_+·) ih

theorem scaled_zero (f : Polynomial ℕ) (S : Finset ℕ)
    (hz : ∀ i ∈ S, Red O (d*Check.value σ (L.label i)) 0) :
    Red O (d*∑ i ∈ S, (f.coeff i:K)*Check.value σ (L.label i)) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using Red.zero O
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,mul_add,mul_left_comm]
    have ha := (Red.nat O (f.coeff i)).mul (hz i (Finset.mem_insert_self i S))
    simpa only [mul_zero,zero_add] using ha.add (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

theorem Encodes.select (h : Encodes L σ r a) (hw : Window O σ d L l)
    (hd : Fits r.deg L.size) (hm : r.mass < radix) :
    Red O (d*(a-Check.eval σ (read L r l))) 0 := by
  obtain ⟨f,hf,hm',hv⟩ := h hd
  let g := f.map (Nat.castRingHom K)
  let S := g.support ∪ l.toFinset
  have hs : g.support ⊆ S := Finset.subset_union_left
  have hh : l.toFinset ⊆ S := Finset.subset_union_right
  have he := hv.value_eq
  rw [Polynomial.sum_eq_of_subset _ (by intro;rw [zero_mul]) hs] at he
  simp only [g,coeff_map,Nat.coe_castRingHom] at he
  have hk (i : ℕ) : Check.value σ (L.label i) =
      atIndex L.size (σ 3) (σ 2) (σ 11) (σ 5) i := eval_key _ _ _ _ _
  have ha : (∑ i ∈ S, (f.coeff i:K)*Check.value σ (L.label i)) = a := by
    simpa only [hk] using he
  have hb : (∑ i ∈ l.toFinset, (f.coeff i:K)*Check.value σ (L.label i)) =
      Check.eval σ (read L r l) := by
    rw [eval_read,← List.sum_toFinset _ hw.unique]
    apply Finset.sum_congr rfl
    intro i hi
    rw [read_digit hf (hm'.trans_lt hm) (hw.inside i (List.mem_toFinset.mp hi))]
  rw [← ha,← hb,← Finset.sum_sdiff_eq_sub hh]
  exact scaled_zero f _ fun i hi => hw.drop i
    (fun h => (Finset.mem_sdiff.mp hi).2 (List.mem_toFinset.mpr h))

end Wide

end Single

end J2.ThreeNinetyOne.Eleven
