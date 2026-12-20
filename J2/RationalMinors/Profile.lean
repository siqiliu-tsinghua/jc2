module

public import J2.RationalMinors.Crossing
public import J2.Residue.Half

/-! # The horizontal and directional data for one denominator -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q U V B H : Plane K} {z : K}
  {r s u b A q D c M k d N e m n w t j p i : ℕ}

structure Profile (P U : Plane K) (m w u t : ℕ) : Prop where
  pos : 0 < m
  up : 0 < u
  height : Bound (axis 1) P m
  side : Bound (dir (-1) u) P t
  coord : U = reindex (dir (-1) u) t 1 P
  unit : (slice U m).eval 0 = 1
  ne : slice P m ≠ 0
  degree : (slice P m).natDegree = u*m
  total : Bound (dir 1 1) P ↑(u*m+m:ℕ)
  light : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m
  zero : (slice P m).rootMultiplicity 0 = w

theorem Profile.pow (h : Profile P U m w u t) (hp : 0 < p) :
    Profile (P^p) (U^p) (p*m) (p*w) u (p*t) := by
  refine ⟨Nat.mul_pos hp h.pos,h.up,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact h.height.pow p
  · rw [Nat.cast_mul]
    exact h.side.pow p
  · rw [Nat.cast_mul,h.side.reindex_pow,h.coord]
  · have hy : Bound (axis 1) U m := by rw [h.coord]; exact reindex_y _ h.height
    rw [hy.slice_pow,eval_pow,h.unit,one_pow]
  · rw [h.height.slice_pow]
    exact pow_ne_zero _ h.ne
  · rw [h.height.slice_pow,natDegree_pow,h.degree,mul_left_comm]
  · rw [mul_left_comm u,← mul_add, Nat.cast_mul]
    exact h.total.pow p
  · intro x hx
    rw [h.height.slice_pow,order_pow h.ne]
    exact Nat.mul_lt_mul_of_pos_left (h.light x hx) hp
  rw [h.height.slice_pow,order_pow h.ne,h.zero]

variable [CharZero K] [IsAlgClosed K]

theorem Profile.mixture (h : Profile P U m w u t) (hj : Mixed P Q)
    (hq : Bound (dir (-1) u) Q j) (hv : V = reindex (dir (-1) u) j 1 Q)
    (he : t+e = j) (hN : 0 < N) (d : ℕ) (z : K) :
    ∃ B L, Minors.Table (center z U) (center z V) B m N d L ∧
      border B = border (center z U) ∧ Cap m w u e N d L := by
  have hy : Bound (axis 1) U m := by rw [h.coord]; exact reindex_y _ h.height
  obtain ⟨B,L,l,hb⟩ := local_table hy h.pos h.unit V hN d
  have hcap : Cap m w u e N d L := by
    have hu := h.unit
    rw [h.coord] at hu
    rw [h.coord,hv] at l
    rw [h.coord] at hb
    intro r l' n
    exact cap_mixed (h := r) (i := l') (n := n) hj h.height h.pos h.side hq hu h.ne h.degree h.up h.total
      rfl h.light h.zero he l hb
  have l' := l.centered h.pos z
  exact ⟨_,_,l',by rw [border_center,hb,border_center],hcap.centered l l' h.pos⟩

theorem Profile.pair (h : Profile P U m w u t) (v : Profile Q V n i u j)
    (hj : Keller P Q) (hp : 0 < p) (hk : 0 < k) (he : p*t+e = k*j)
    (hN : 0 < N) (d : ℕ) (z : K) :
    ∃ B L, Minors.Table (center z U ^ p) (center z V ^ k) B (p*m) N d L ∧
      border B = border (center z U ^ p) ∧ Cap (p*m) (p*w) u e N d L := by
  have a := h.pow hp
  have c := v.pow hk
  have hm : Powered (P^p) (Q^k) := ⟨P,Q,p,k,hj,hp,rfl,rfl⟩
  rw [← map_pow,← map_pow]
  exact a.mixture hm.mixed c.side c.coord he hN d z

end J2.RationalMinors
