module

public import J2.Poles.DirectReverse

/-! # Simultaneous moments at all roots of maximal multiplicity -/

@[expose] public section
noncomputable section
namespace J2.Poles.Direct
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q R U V G : Plane K} {f g A B W : K[X]} {z v J u y₀ : K}
    {r s D c k γ H a b d m n N i j t l : ℕ}

open scoped Classical

variable [CharZero K] [IsAlgClosed K]
    (e : Grid r s D c k a b d m n N i)
    (w : Window r s D c H γ m n N i l t)
    (h : Data r s D c H γ P Q R f J)
    (hk : 0 < k)
    (hl : ∀ z : K, f.rootMultiplicity z ≠ k → f.rootMultiplicity z ≤ l)

include w h hk hl in
theorem Window.sum (hj : j ≤ i)
    (hv : AtIndex (P^m) (G*Q^n) (m*(r*H)) N j v) :
    ∃ p : K → K, (∑ z ∈ group f k, p z) = v ∧
      ∀ z ∈ group f k, Read P Q G z m n r k N j (p z) := by
  rw [← Nat.mul_assoc] at hv
  have hr := Nat.zero_lt_of_lt h.left
  obtain ⟨p,he,hp⟩ := hv.root_sum (c:=1) (by
    rw [map_one,one_mul,map_pow,h.first,← pow_mul,Nat.mul_comm r]) one_ne_zero
    h.monic h.degree (Nat.mul_pos w.mp hr) w.hp (by have := w.size; omega)
  refine ⟨p,?_,?_⟩
  · rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have ht := (GD.root_mem h.monic.ne_zero).mp hz
    have hx := hp z ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
    rw [Nat.mul_assoc] at hx
    exact w.quiet h ht (hl z (mt (mem_group hk).mpr hn)) hj hx
  intro z hz
  have hm := (mem_group hk).mp hz
  have ht := hp z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rwa [hm,Nat.mul_assoc] at ht

include e w h hk hl in
theorem Grid.moments :
    ∃ p : K → K, InitialMoments (group f k) p t ∧
      ∀ z ∈ group f k, Point r s k b d m n (amplitude f k z) J (p z) := by
  have hm := Nat.mul_pos w.mp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) w.hp)
  have he (j : ℕ) (hj : j < i) (G : Plane K) (v : K)
      (hv : AtIndex (P^m) (G*Q^n) (m*(r*H)) N j v) : v = 0 := by
    obtain ⟨p,ha,hp⟩ := w.sum h hk hl hj.le hv
    rw [← ha]
    exact Finset.sum_eq_zero fun z hz =>
      e.early h.toFace ((mem_group hk).mp hz) hj (hp z hz)
  obtain ⟨T,L,ht,_⟩ := prepared (h.table.monic.pow m).border_monic
    (h.table.monic.pow m).border_degree hm (by have := w.size; omega : 0 < N) (1*Q^n)
  have hv : AtIndex (P^m) (1*Q^n) (m*(r*H)) N i (entry L i (m*(r*H)-1)) :=
    ⟨_,_,ht,rfl⟩
  obtain ⟨p,_,hp⟩ := w.sum h hk hl le_rfl hv
  refine ⟨p,?_,fun z hz => e.point h.toFace ((mem_group hk).mp hz) (hp z hz)⟩
  intro j hj
  obtain ⟨u,hu,hw⟩ := w.sum h hk hl le_rfl (w.test h hj he)
  rw [← hu]
  refine Finset.sum_congr rfl fun z hz => ?_
  have ha := e.weight h.toFace ((mem_group hk).mp hz) (hp z hz) (hw z hz)
  simpa using ha.symm

end J2.Poles.Direct
