module

public import J2.Eight351.Propagation
public import J2.Poles.TripleFour
public import J2.Poles.ResidueCap
public import J2.Poles.DoubleBox

/-! # A second split would violate the sixfold spacing of the poles -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

open Octuple Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K} {p q r i : ℕ}

private theorem impossible_split (hp : 0 < p) (hu : p ≤ 4) (he : k+6*p = 60)
    (hr : 0 < r) (hd : 6 ∣ r) (hl : (p+1)*r ≤ k)
    (hq : q = 1 ∨ q = 2) (hs : k ∣ q*r) : False := by
  rw [show k = 60-6*p by omega] at hs
  rcases hq with rfl|rfl <;> interval_cases p <;> norm_num at hs hl <;> omega

variable [CharZero K] [IsAlgClosed K]

theorem terminal (h : Poles.Data 2 3 3 2 30 4 P Q D f J) (s : Trio f z w u)
    (o : OuterOrders P 60 6) (hp : 0 < p) (hp' : p ≤ 8) (he : k+6*p = 60)
    (hf : Level (dir p 1) P 60) (hz : (faceCol (dir p 1) 60 P).rootMultiplicity 0 = k) :
    Bound (axis 0) P 6 := by
  by_contra hn
  have ho : Top (dir p 1) P 60 := top_of_mem hf o.vertex (by simp [wt_idx])
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ :=
    next_from_integral (m := 60) hp ho hz (l := 6) (by omega) hn
  have hv : 0 < v 0 := (mul_pos (Int.natCast_pos.mpr hp) hy).trans hx
  have hL : v 0*(6:ℤ) < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by omega))
  have hg : Gaps (p+1) (faceCol v L P) := Poles.separated hy hx
  obtain ⟨x,_,hr,hr'⟩ := hg.order_at_zero (ht.faceCol_ne hv.ne') (by omega)
  have hdv := o.orders hy hv.ne' hL ht x
  have hlim : p ≤ 4 := by
    have := Nat.mul_le_mul_left (p+1) (Nat.le_of_dvd hr hdv)
    omega
  obtain ⟨q,hq,hs⟩ := propagate h s hp hlim he hf hz
  exact impossible_split hp hlim he hr hdv (by omega) hq
    (hs.next hp hf (l := 6) (by omega) hy hx hl ht x)

end J2.Eight351
