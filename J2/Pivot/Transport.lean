module

public import J2.Pivot.Change

/-! # Transporting entire derivative products to a smaller residue class -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial Residue

variable {K L : Type*} [Field K] [Field L] {F G U V : Polynomial L} {a : K}
  {h : Point K L} {s : Multiset L} {u v c d : L} {m n i j : ℕ}

theorem Scaled.weights (he : Scaled u v c G V) (h : Point K L) (s : Multiset L) :
    h.weight (s.map fun z => u*z+v) G = h.ν c^s.card * h.weight s V := by
  simp only [Point.weight,Multiset.map_map,Function.comp_def,he.eval,map_mul]
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]

theorem Scaled.whole (hp : Scaled u v c F U) (hq : Scaled u v d G V) (h : Point K L)
    (hu : u ≠ 0) (hc : c ≠ 0) :
    h.weight F.roots G = h.ν d^U.roots.card * h.weight U.roots V := by
  rw [← hp.roots hu hc,hq.weights]

open scoped Classical

theorem Scaled.full (hp : Scaled u (h.ι a) c F U) (hu : u ≠ 0) (hc : c ≠ 0)
    (hr : h.ν u < 1) (hs : s ≤ U.roots) (ht : ∀ z ∈ s, h.ν z ≤ 1)
    (hd : (h.block a F.roots).card ≤ s.card) :
    s.map (fun z => u*z+h.ι a) = h.block a F.roots := by
  apply Multiset.eq_of_le_of_card_le _ (by rw [Multiset.card_map]; exact hd)
  apply Multiset.le_filter.mpr
  constructor
  · exact (Multiset.map_le_map hs).trans_eq (hp.roots hu hc)
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
  rw [Point.Close,add_sub_cancel_right,map_mul]
  exact (mul_le_of_le_one_right zero_le (ht z hz)).trans_lt hr

namespace Point

variable {P Q : Plane K} {A B : ℕ}

def line (h : Point K L) (i : ℕ) (P : Plane K) := h.crit (h.e^i) P
def base (P : Plane K) := derivative (border P)
def portion (h : Point K L) (i : ℕ) (P : Plane K) := h.part (h.line i P) (base P)
def piece (h : Point K L) (i : ℕ) (P : Plane K) (z : K) :=
  h.block z (h.line i P).roots

def total (h : Point K L) (i : ℕ) (P Q : Plane K) :=
  h.weight (h.portion i P) (h.line i Q)
def single (h : Point K L) (i : ℕ) (P Q : Plane K) (z : K) :=
  h.weight (h.piece i P z) (h.line i Q)

theorem line_lift (h : Point K L) (P : Plane K) (hi : 0 < i) :
    h.Lift (h.line i P) (base P) := (h.specialize P hi).deriv

theorem portion_le (h : Point K L) (i : ℕ) (P : Plane K) :
    h.portion i P ≤ (h.line i P).roots :=
  h.pieces_le _ _

theorem portion_unit (hz : u ∈ h.portion i P) : h.ν u ≤ 1 := by
  obtain ⟨_,_,hu⟩ := (mem_pieces.mp hz).2
  exact hu.le

theorem piece_le (h : Point K L) (i : ℕ) (P : Plane K) (a : K) :
    h.piece i P a ≤ (h.line i P).roots :=
  Multiset.filter_le _ _

theorem piece_unit (hz : u ∈ h.piece i P a) : h.ν u ≤ 1 := (mem_block.mp hz).2.le

variable [IsAlgClosed L]

theorem piece_card (h : Point K L) (hi : 0 < i) (hf : base P ≠ 0) (a : K) :
    (h.piece i P a).card = (base P).rootMultiplicity a :=
  (h.line_lift P hi).count hf a

variable [IsAlgClosed K]

theorem portion_card (h : Point K L) (hi : 0 < i) (hf : base P ≠ 0) :
    (h.portion i P).card = (base P).natDegree :=
  (h.line_lift P hi).part_count hf

theorem transport (h : Point K L) (hi : 0 < i) (ha : 0 < A) (hb : 0 < B)
    (hp : Bound (inward A B) (center a P) (-(m:ℤ)))
    (hq : Bound (inward A B) (center a Q) (-(n:ℤ))) (hm : A ≤ m) (hn : A+j = n)
    (hf : base P ≠ 0) (hg : base (move a A B m P) ≠ 0)
    (hd : (base P).rootMultiplicity a = (base (move a A B m P)).natDegree) :
    h.single (i*B) P Q a =
      h.r^(i*j*(base P).rootMultiplicity a) *
        h.total i (move a A B m P) (move a A B n Q) := by
  have he := pow_ne_zero i h.en
  have h₁ := move_crit h he hp (Nat.add_sub_of_le hm)
  have h₂ := move_crit h he hq hn
  have hr : h.ν ((h.e^i)^A) < 1 := by
    rw [← pow_mul,map_pow]
    exact pow_lt_one₀ zero_le h.small (Nat.mul_pos hi ha).ne'
  rw [← pow_mul h.e i B] at h₁ h₂
  have ht := h₁.full (pow_ne_zero _ he) (pow_ne_zero _ he) hr (h.portion_le i _)
    (fun _ hz => portion_unit hz) ((h.piece_card (Nat.mul_pos hi hb) hf a).trans
      (hd.trans (h.portion_card hi hg).symm)).le
  rw [single,piece,line,line,← ht,h₂.weights,h.portion_card hi hg,← hd,map_pow,map_pow,
    pow_mul,pow_mul]
  rfl

end Point

end J2.Pivot
