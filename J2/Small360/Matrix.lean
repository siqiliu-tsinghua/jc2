module

public import J2.Small360.Slots
public import J2.Minors.Diagonal
public import J2.Minors.RankOne
public import J2.Residue.FirstWidth

/-! # The first nonzero coefficient of the principal minor -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
namespace Frame
variable (h : Frame P Q R f J D c B a v)
include h
open Minors Hankel
variable {p : K → K[X]} {M : ℕ → K[X]} {d : ℕ}
    {r' q' : Slot f.roots.toFinset f.roots.toFinset}

omit [CharZero K] [IsAlgClosed K] in
theorem cell (hp : ∀ z ∈ f.roots.toFinset, (p z).eval 0 = z ∧ Block P Q z (p z) a v)
    (hz : z ∈ f.roots.toFinset) (hi : 2*i ≤ step a v r'+step a v q')
    (ht : Value (center z P)
      (center z (pairBasis p f.roots.toFinset r'*pairBasis p f.roots.toFinset q'*Q)) 10 512 i w) :
    w ≠ 0 ↔ 2*i = step a v r'+step a v q' ∧ r' = q' ∧ z = centre r' := by
  have hv := fun y hy => (hp y hy).1
  have he := (pairBasis_depth hv z r').mul (pairBasis_depth hv z q')
  have hu := steps h.setup.ap hz hi
  exact ((hp z hz).2 (Nat.add_le_add (depth_le z r') (depth_le z q')) (by
    have := steps_le (a := a) (v := v) r'
    have := steps_le (a := a) (v := v) q'
    omega) he ht hu.1).trans hu.2

omit [CharZero K] in
theorem diagonal (hp : ∀ z ∈ f.roots.toFinset, (p z).eval 0 = z ∧ Block P Q z (p z) a v)
    (r q : Slot f.roots.toFinset f.roots.toFinset) (g : K[X])
    (hg : Read P (pairBasis p f.roots.toFinset r*pairBasis p f.roots.toFinset q*Q)
      P (2*B) 512 g) (i : ℕ) (hi : 2*i ≤ step a v r+step a v q) :
    g.coeff i ≠ 0 ↔ 2*i = step a v r+step a v q ∧ r = q := by
  obtain ⟨S,hs,rfl⟩ := hg
  rw [slice_coeff]
  have hm : (border P).rootMultiplicity (centre r) = 10 := by
    rw [h.data.first,order_pow h.data.monic.ne_zero,h.order (at_mem r)]
  have hd : 10 < 2*B := by have := h.setup.level;have := h.setup.index;omega
  have hi' : i < 512 := by
    have he := h.setup
    have := steps_le (a := a) (v := v) r
    have := steps_le (a := a) (v := v) q
    unfold Setup at he
    omega
  have hv := hs.select_local hm (by decide) hd hi'
  have hy : Value (center (centre r) P)
      (center (centre r) (pairBasis p f.roots.toFinset r*pairBasis p f.roots.toFinset q*Q))
      10 512 i (entry S i (2*B-1)) := by
    apply hv
    intro t k x hn hk he hx
    rw [h.data.first,order_pow h.data.monic.ne_zero] at he
    have hz : t ∈ f.roots.toFinset := (GD.root_mem h.data.monic.ne_zero).mpr (by omega)
    rw [h.order hz] at he
    subst k
    by_contra h₀
    exact hn ((h.cell hp hz hi hx).mp h₀).2.2
  exact (h.cell hp (at_mem r) hi hy).trans (by simp)

theorem sharp (ht : Minors.Table P Q P (2*B) 512 d M)
    (hd : (B/5)+(B/5) = d+1) :
    Sharp (principalDet M (d+1)) ((B/5)*(14*a+15*v)) := by
  obtain ⟨_,_,_,s⟩ := h.family
  obtain ⟨p,hp⟩ := h.blocks s
  let S := f.roots.toFinset
  have hh : S.card = B/5 := h.card
  let e := Fintype.equivFinOfCardEq (α := Slot S S) (show Fintype.card (Slot S S) = d+1 by
    simpa only [Slot,Fintype.card_sum,Fintype.card_coe,hh] using hd)
  exact ht.diagonal e (pairBasis p S) (fun r => by
    simpa only [hh,hd] using pairBasis_low p r)
    (pairBasis_free fun z hz => (hp z hz).1)
    (step a v) (by rw [sum_steps,hh]) (h.diagonal hp)

end Frame

end J2.Small360
