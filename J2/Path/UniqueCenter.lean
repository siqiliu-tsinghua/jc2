module

public import J2.Path.Sieve
public import J2.Cover.Orbit

/-! # Uniqueness of a horizontal centre from the list of paths -/

@[expose] public section
noncomputable section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] {P Q T : Plane K} {r s A b M lo hi : ℕ}

theorem Horizontal.order_zero (h : Horizontal P Q T r s A b) (hc : Centered P Q r s A b M) :
    (row T).rootMultiplicity 0 = M := by
  have hb := h.bottom 0
  simp only [translateX,map_zero,add_zero,subst_id] at hb
  apply Nat.mul_left_cancel h.data.left_pos
  exact_mod_cast neg_injective (hb.unique hc.lower)

def Sieve.Track.no_room (r s A b M : ℕ) (t : Track) : Bool :=
  let w := t.candidate.shape
  decide (t.candidate.g = A+b → t.height = b → w.r = r → w.s = s → A < M+t.route.endpoint)

/-- A second heavy centre would need room for an entire admissible path. -/
theorem Horizontal.unique_by_tracks [IsAlgClosed K] (h : Horizontal P Q T r s A b)
    (hc : Centered P Q r s A b M) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi)
    (hj : (closedTracks lo hi).all (Track.no_room r s A b M) = true) :
    ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b := by
  intro t ht
  by_contra! hg
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hm⟩ := h.routed hg hl hh
  have hu := List.all_eq_true.mp hj _ hm
  simp only [Track.no_room,track,decide_eq_true_eq,forall_const] at hu
  have hx := Cover.two_orders h.ne (Ne.symm ht)
  rw [h.order_zero hc,h.degree] at hx
  omega

end J2
