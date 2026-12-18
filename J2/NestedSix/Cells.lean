module

public import J2.NestedSix.Block
public import J2.OneFifty.Endgame
public import J2.Small360.Slots
public import J2.Minors.Diagonal
public import J2.Residue.FirstWidth

/-! # Separating the mixed entries of the four by four moment matrix -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}


open Minors Hankel Small360

variable {s : Finset K} {r' q' : Slot s s} {p : K → K[X]} {M : ℕ → K[X]}

def rise : Slot s s → ℕ := Sum.elim (fun _ => 12) (fun _ => 13)

omit [Field K] in
theorem rises (r : Slot s s) : 12 ≤ rise r ∧ rise r ≤ 13 := by
  cases r <;> simp [rise]

omit [Field K] in
theorem depth_eq (hz : z ∈ s) (r : Slot s s) :
    12+depth z r = rise r+(if z = centre r then 0 else 1) := by
  cases r with
  | inl i => by_cases h : z = i.val <;> simp [rise,centre,depth,hz,h]
  | inr i => by_cases h : z = i.val <;> simp [rise,centre,depth,hz,h,i.property]

theorem Model.order (h : Model P Q R f J a) (hz : z ∈ f.roots.toFinset) :
    f.rootMultiplicity z = 10 := by
  by_cases h₀ : z = 0
  · rw [h₀,h.zero]
  by_cases h₁ : z = a
  · rw [h₁,h.other]
  have := (GD.root_mem h.monic.ne_zero).mp hz
  have ht := three_orders h.monic.ne_zero h.nz (Ne.symm h₁) (Ne.symm h₀)
  rw [h.zero,h.other,h.degree] at ht
  omega

theorem Model.card (h : Model P Q R f J a) : f.roots.toFinset.card = 2 := by
  have he : f.roots.toFinset = {a,0} := by
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      by_contra! hn
      have ht := three_orders h.monic.ne_zero h.nz hn.1.symm hn.2.symm
      rw [h.zero,h.other,h.degree,h.order hz] at ht
      omega
    rw [GD.root_mem h.monic.ne_zero]
    rintro (rfl|rfl)
    · rw [h.other]; decide
    · rw [h.zero]; decide
  rw [he,Finset.card_pair h.nz]

theorem cell (hp : ∀ z ∈ s, (p z).eval 0 = z ∧ Local P Q z (p z))
    (hz : z ∈ s) (hi : i ≤ rise r'+rise q')
    (ht : Value (center z P) (center z (pairBasis p s r'*pairBasis p s q'*Q)) 20 512 i w) :
    (i < rise r'+rise q' ∨ i = 26 ∨ z ≠ centre r' ∨ z ≠ centre q' → w = 0) ∧
    (i = 25 → rise r'+rise q' = 25 → z = centre r' → z = centre q' → w ≠ 0) := by
  have hv := fun y hy => (hp y hy).1
  have he := (pairBasis_depth hv z r').mul (pairBasis_depth hv z q')
  have hu := depth_eq hz r'
  have hq := depth_eq hz q'
  have := rises r'
  have := rises q'
  have hh := (hp z hz).2 (Nat.add_le_add (depth_le z r') (depth_le z q')) (by omega) he ht
  constructor
  · intro h
    apply hh.1
    rcases h with h|h|h|h
    · omega
    · omega
    · rw [ite_eq_right h] at hu
      omega
    · rw [ite_eq_right h] at hq
      omega
  intro e h hr hq'
  apply hh.2 e
  rw [ite_eq_left hr] at hu
  rw [ite_eq_left hq'] at hq
  omega

variable [IsAlgClosed K]

theorem Model.entry (h : Model P Q R f J a)
    (hp : ∀ z ∈ f.roots.toFinset, (p z).eval 0 = z ∧ Local P Q z (p z))
    (r q : Slot f.roots.toFinset f.roots.toFinset)
    (hg : Read P (pairBasis p f.roots.toFinset r*pairBasis p f.roots.toFinset q*Q)
      P 40 512 g) (hi : i ≤ rise r+rise q) :
    (i < rise r+rise q ∨ i = 26 ∨ centre r ≠ centre q → g.coeff i = 0) ∧
    (i = 25 → rise r+rise q = 25 → centre r = centre q → g.coeff i ≠ 0) := by
  obtain ⟨S,hs,rfl⟩ := hg
  rw [slice_coeff]
  have hm : (border P).rootMultiplicity (centre r) = 20 := by
    rw [h.first,order_pow h.monic.ne_zero,h.order (at_mem r)]
  have hi' : i < 512 := by have := rises r; have := rises q; omega
  have hy := hs.select_local hm (by decide) (by decide) hi' (by
    intro t k x hn hk he hx
    rw [h.first,order_pow h.monic.ne_zero] at he
    have hz : t ∈ f.roots.toFinset := (GD.root_mem h.monic.ne_zero).mpr (by omega)
    rw [h.order hz] at he
    subst k
    exact (cell hp hz hi hx).1 (.inr (.inr (.inl hn))))
  simpa using cell hp (at_mem r) hi hy

end J2.NestedSix
