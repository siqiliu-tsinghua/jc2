module

public import J2.DoubleSeven.Rim
public import J2.Poles.ReverseFace
public import J2.Poles.Outward

/-! # Integral upper bounds for individual diagonal centres -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

def rev (P : Plane K) := reindex (dir 1 1) 40 1 P

omit [CharZero K] [IsAlgClosed K] in
theorem rev_shift (hp : Bound (dir 1 1) P 40) (z : K) :
    center z (rev P) = rev (J2.tilt z P) := by
  simpa only [rev,center,J2.tilt,shiftY,pow_zero,mul_one] using
    (hp.reverse_shift (m := 1) (n := 0) (by decide) z).symm

namespace Outer

theorem rim_shift (h : Outer P Q R f J) (z : K) :
    (rim (J2.tilt z P)).rootMultiplicity 0 = (rim P).rootMultiplicity z := by
  rw [rim,faceCol_tilt,order_comp (h.top.faceCol_ne (by decide))
    (by rw [derivative_add,derivative_C]; simp)]
  simp [rim]

theorem projected (h : Outer P Q R f J) : ∃ V, Projection (rev P) V 32 288 (-2) 258 := by
  obtain ⟨_,V,_,rfl,s⟩ := h.project (k := 1) (l := 1) (d := 4) (i := 258)
    (by decide) h.boundP rfl (by decide) rfl
  exact ⟨V,s⟩

omit [CharZero K] [IsAlgClosed K] in
theorem border_rev (h : Outer P Q R f J) : border (rev P) = rim P :=
  h.boundP.border_reindex _

private theorem sides {a b r : ℕ}
    (ha : 0 < a) (hb : a < b) (hr : 0 < r) (hu : 8*r < k)
    (hv : 8*(b+r) ≤ k ∨ 8*(b*r) ≤ k) (he : k = 8 ∨ k = 16 ∨ k = 24)
    (hk : l+k = 40) (hd : (b:ℤ)*l+a*k-b*8 ∣ (b*3-(a:ℤ))*(8*r)) :
    k = 24 ∧ a = 1 ∧ b = 2 := by
  have := Nat.le_mul_of_pos_right b hr
  have hl : b ≤ 3 := by omega
  have hs : (l = 32 ∧ k = 8) ∨ (l = 24 ∧ k = 16) ∨ (l = 16 ∧ k = 24) := by omega
  interval_cases b <;> interval_cases a
  all_goals rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hd <;> omega

/-- A root of multiplicity eight or sixteen reaches the horizontal axis.
At multiplicity twenty-four the only intervening possibility would split
into three groups of eight. -/
theorem to_axis (h : Outer P Q R f J) (ho : (rim P).rootMultiplicity 0 = k)
    (he : k = 8 ∨ k = 16 ∨ k = 24) (hk : l+k = 40) :
    Bound (axis 0) P l ∨
    (k = 24 ∧ Top (dir 2 1) P 56 ∧ ∀ z : K, (faceCol (dir 2 1) 56 P).rootMultiplicity z ≤ 8) := by
  by_cases hn : Bound (axis 0) P l
  · exact .inl hn
  obtain ⟨v,L,hy,hx,hl,ht,hd,hz⟩ := next_from_diagonal (m := 40) h.top ho hk hn
  obtain ⟨i,j,hi,hij,hc,_,ht',hf⟩ := primitive ht hy hx hl
  rw [hf] at hd hz
  have hw : (j:ℤ)*8 < j*l+i*(k:ℤ) :=
    (mul_lt_mul_of_pos_left (by omega : (8:ℤ) < l) (by omega : (0:ℤ) < j)).trans_le
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨r,hr,hu,hv,hdiv⟩ := h.obstruction hi hij hc ht' hw hd hz
  obtain ⟨rfl,rfl,rfl⟩ := sides hi hij hr hu (hv.imp_left And.left) he hk hdiv
  obtain rfl : l = 16 := by omega
  have t : Top (dir 2 1) P 56 := ht'
  have hd' : (faceCol (dir 2 1) 56 P).natDegree = 24 := hd
  have hz' : (faceCol (dir 2 1) 56 P).rootMultiplicity 0 < 24 := hz
  have hg : Gaps 2 (faceCol (dir 2 1) 56 P) := faceCol_gaps (by decide) (by decide) _ _
  have hs (z : K) : 8 ∣ (faceCol (dir 2 1) 56 P).rootMultiplicity z :=
    h.guides.2.orders (by decide) (by decide) (by decide) t z
  refine .inr ⟨rfl,t,fun z => ?_⟩
  by_cases h0 : z = 0
  · subst z
    obtain ⟨u,_,hh,hv'⟩ := hg.order_at_zero (t.faceCol_ne (by decide)) (by omega)
    have := Nat.le_of_dvd hh (hs u)
    omega
  have := hg.order_bound h0
  have := hs z
  omega

end Outer

end J2.DoubleSeven
