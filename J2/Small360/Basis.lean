module

public import J2.Small360.Block

/-! # A polynomially moving Hermite basis -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Minors
variable {K : Type*} [Field K] {s : Finset K} {z : K} {p : K → K[X]}
    {r q : Slot s s} {a v i j : ℕ}

def moving (p : K → K[X]) (s : Finset K) : Plane K := ∏ z ∈ s, line (p z)

theorem moving_bound (p : K → K[X]) (s : Finset K) :
    Bound (axis 1) (moving p s) s.card := by
  induction s using Finset.induction_on with
  | empty => simpa [moving] using bound_C (axis 1) (1:K)
  | @insert z s hz ih =>
    rw [moving,Finset.prod_insert hz,Finset.card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one,
      add_comm (s.card:ℤ)]
    exact (line_bound (p z)).mul ih

theorem moving_border (hp : ∀ z ∈ s, (p z).eval 0 = z) : border (moving p s) = nodes s := by
  rw [moving,map_prod,nodes]
  exact Finset.prod_congr rfl fun z hz => by rw [line_border,hp z hz]

def pairBasis (p : K → K[X]) (s : Finset K) : Slot s s → Plane K :=
  Sum.elim (fun i => moving p (s.erase i.val))
    (fun i => moving p s * moving p (s.erase i.val))

theorem pairBasis_low (p : K → K[X]) (r : Slot s s) :
    Low (pairBasis p s r) (s.card+s.card) := by
  cases r with
  | inl i =>
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨_,i.property⟩)
    apply (moving_bound p (s.erase i.val)).mono
    rw [Finset.card_erase_of_mem i.property]
    omega
  | inr i =>
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨_,i.property⟩)
    apply ((moving_bound p s).mul (moving_bound p (s.erase i.val))).mono
    rw [Finset.card_erase_of_mem i.property]
    omega

theorem pairBasis_free (hp : ∀ z ∈ s, (p z).eval 0 = z) : FreeBorder (pairBasis p s) := by
  have h (z : K) : border (moving p (s.erase z)) = nodes (s.erase z) :=
    moving_border fun w hw => hp w (Finset.mem_erase.mp hw).2
  intro w hw
  apply probes_free (fun _ => 0) s s w
  rw [← hw]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases r <;> simp only [pairBasis,probes,Sum.elim_inl,Sum.elim_inr,map_mul,
    lines_border,moving_border hp,h]

theorem moving_depth (hp : ∀ z ∈ s, (p z).eval 0 = z) (z : K) :
    Depth z (p z) (if z ∈ s then 1 else 0) (moving p s) := by
  split
  next hz =>
    refine ⟨moving p (s.erase z),?_,?_⟩
    · exact (Finset.mul_prod_erase s (fun i => line (p i)) hz).symm.trans
        (by rw [pow_one];rfl)
    rw [moving_border (fun w hw => hp w (Finset.mem_erase.mp hw).2)]
    exact nodes_eval (by simp)
  next hz => exact ⟨_,by rw [pow_zero,one_mul],by rw [moving_border hp]; exact nodes_eval hz⟩

theorem pairBasis_depth (hp : ∀ z ∈ s, (p z).eval 0 = z) (z : K) (r : Slot s s) :
    Depth z (p z) (depth z r) (pairBasis p s r) := by
  have ht (u : K) := moving_depth (s := s.erase u)
    (fun w hw => hp w (Finset.mem_erase.mp hw).2) z
  cases r with
  | inl i => exact ht i.val
  | inr i => exact (moving_depth hp z).mul (ht i.val)

end J2.Small360
