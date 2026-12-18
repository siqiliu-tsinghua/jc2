module

public import J2.Octuple363.Initial

/-! # A checked solve for one layer of the angular Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


abbrev Data := ℕ → ℕ → ℕ → Codes
abbrev Lines := ℕ → Expr

def tag : ℕ → ℕ
  | 1 => 11
  | 2 => 13
  | 3 => 17
  | 4 => 19
  | 5 => 23
  | _ => 29

def marker (t k m : ℕ) :=
  if t = 0 ∧ k = (m+3)/4 then tag m else key t k m

def slot (D : Data) (t k m : ℕ) : Expr :=
  if Cell t k m then term (D t k m) else []

def current (D : Data) (m t i j : ℕ) : Expr :=
  if j = m then
    if Cell t i j then [(marker t i j,lit 1)] else []
  else slot D t i j

def angular (D : Data) (m k : ℕ) :=
  total (k+1) fun i => total (m+1) fun j =>
    coeff (Fold.jacWeight 7 11 i j (k-i) (m-j))
      (mul (current D m 0 i j) (current D m 1 (k-i) (m-j)))

/-- Each row used in the solve is multiplied by a polynomial in the angular
parameter. The entries in the long correction may have degree up to 198. -/
def weightedRows (L : Lines) : Codes → Terms
  | [] => .nil
  | (i,c)::s => Terms.collect (Check.Packed.scale 1 (word c) (L i)) (weightedRows L s)

def wideTerm (q : Codes) : Expr := q.map fun x => (x.1,Bands.load 256 x.2)

def proves (d : ℕ) (L : Lines) (A : Expr) (w q : Codes) :=
  trees (Terms.collect A (Terms.collect (Check.Packed.scale 1 (word d) (wideTerm q))
    (weightedRows L w)))

variable {L : Lines} {w : Codes} {k t : ℕ} {D : Data}

def Fits (T : Charts K) (D : Data) (t k m : ℕ) :=
  Holds (assign T) (slot D t k m) (T t k m)

def Known (T : Charts K) (D : Data) (m : ℕ) :=
  ∀ t ≤ 1, ∀ k j, j ≤ m → Fits T D t k j

theorem weightedRows_ok (h : ∀ i, Holds σ (L i) 0) (w : Codes) :
    Rep σ (weightedRows L w) 0 := by
  induction w with
  | nil => exact rfl
  | cons a w ih =>
    obtain ⟨i,c⟩ := a
    have he := ih.collect ((h i).scale 1 (word_ok σ c))
    rw [mul_zero,zero_add] at he
    exact he

theorem wide_ok (σ : ℕ → K) (q : Codes) :
    ∃ u, Holds σ (wideTerm q) u := by
  induction q with
  | nil => exact ⟨0,rfl⟩
  | cons a q ih =>
    obtain ⟨i,c⟩ := a
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := Bands.load_ok (value σ 2) (by decide : 256 ≤ 256) c
    exact ⟨_,_,_,hy,hx,rfl⟩

theorem proves_ok [CharP K 59] (h : ∀ i, Holds σ (L i) 0) (hd : root σ n = 0)
    (ha : Holds σ A u) (hv : proves n L A w q = true) : u = 0 := by
  obtain ⟨y,hy⟩ := wide_ok σ q
  have he := (weightedRows_ok h w).collect (hy.scale 1 (word_ok σ n))
  rw [hd,mul_zero,zero_mul,zero_add] at he
  exact trees_ok (inserted he ha) hv

theorem marker_ok (T : Charts K) (ht : t ≤ 1) (hk : k ≤ 9) (hl : 1 ≤ m) (hm : m ≤ 6) :
    value (assign T) (marker t k m) = T t k m := by
  rw [marker]
  split
  · rename_i hh
    obtain ⟨rfl,rfl⟩ := hh
    interval_cases m <;> rw [value_prime _ (by decide)] <;> rfl
  exact key_ok _ ht hk hm

theorem current_ok (h : Scheme T) (hm : m+1 ≤ 6) (g : Known T D m) (ht : t ≤ 1)
    (hj : j ≤ m+1) : Holds (assign T) (current D (m+1) t i j) (T t i j) := by
  rw [current]
  split
  · split
    · rename_i hc
      rw [← marker_ok T ht (hc.small (by omega)).2 (by omega) (by omega)]
      exact atom _ _
    rename_i hc
    exact not_ne_iff.mp (mt (h.sparse _ _ _ (by omega)) hc)
  exact g t ht i j (by omega)

theorem angular_ok [CharP K 59] (h : Scheme T) (hm : m+1 ≤ 6) (g : Known T D m) (k : ℕ) :
    Holds (assign T) (angular D (m+1) k) 0 := by
  rw [← h.jac k (m+1) hm (by omega)]
  unfold bracket Fold.row angular
  apply total_ok
  intro i _
  apply total_ok
  intro j hj
  rw [mul_assoc]
  exact coeff_ok _ ((current_ok h hm g (by decide) (by omega)).mul
    (current_ok h hm g (by decide) (by omega)))

end Verify

end J2.Octuple363
