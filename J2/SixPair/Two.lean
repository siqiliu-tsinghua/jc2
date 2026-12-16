module

public import J2.SixPair.Window

/-! # A common top coefficient forces exact degree thirteen in each terminal chart -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue Pivot

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}
  {n m e l p : ℕ}

theorem two_centers (hne : z ≠ w) (hm : i+k = m) (hk : 0 < k)
    (hd : (border T).natDegree = 2*k)
    (hl : Bound (inward 1 1) (center z (x K^i*T)) (-(m:ℤ)))
    (hr : Bound (inward 1 1) (center w (x K^i*T)) (-(m:ℤ))) :
    (border (move z 1 1 m (x K^i*T))).natDegree = k := by
  have hn : border T ≠ 0 := ne_zero_of_natDegree_gt (by rw [hd]; exact Nat.mul_pos (by decide) hk)
  have h₁ := SevenOrbit.root_bound hn hl
  have h₂ := SevenOrbit.root_bound hn hr
  have h₃ := Cover.two_orders hn hne
  have ht : (border T).rootMultiplicity z = k := by omega
  rw [map_mul,map_pow,show center z (x K) = x K from subst_x _ _] at hl
  have hu : Bound (inward 1 1) (center z T) (-(k:ℤ)) :=
    hl.unpad_dir.mono (by omega)
  have he : move z 1 1 m (x K^i*T) = move z 1 1 k T := by
    have hh := ((bound_x K (inward 1 1)).pow i).reindex_mul hu 1
    rw [SevenOrbit.index_x (n := 0) (by omega),pow_zero,one_mul,
      show (i:ℤ)*inward 1 1 0+ -(k:ℤ) = -(m:ℤ) by rw [inward_zero]; omega] at hh
    rw [move,map_mul,map_pow,show center z (x K) = x K from subst_x _ _]
    exact hh
  rw [he]
  exact move_degree (a := 1) (b := 1) hu (by decide) (by decide) ht hk (one_mul _)

namespace Window
variable (h : Window U V z) (g : Window U V w) (hne : z ≠ w)
include h g hne

theorem right_degree (hd : (border V).natDegree = 42) :
    (border (move z 1 1 21 V)).natDegree = 21 := by
  simpa only [pow_zero,one_mul] using two_centers (m := 21) (i := 0) (k := 21)
    hne rfl (by decide) hd (by simpa using h.second) (by simpa using g.second)

theorem remainder_degree (hd : Bound (dir 1 1) (delta v 28 U V) 55)
    (ht : entry (delta v 28 U V) 29 26 ≠ 0) :
    (border (move z 1 1 42 (delta v 28 U V))).natDegree = 13 := by
  have hl := h.lower v
  have hr := g.lower v
  have hh : x K^29 ∣ delta v 28 U V :=
    SevenOrbit.order_two (D := 55) (N := 42) hne hd hl hr
  obtain ⟨T,hT⟩ := hh
  rw [hT] at hd ht hl hr ⊢
  have hb := border_exact (i := 29) (n := 26) (m := 55) hd ht rfl
  exact two_centers (m := 42) (i := 29) (k := 13) hne rfl (by decide) hb hl hr

theorem short (hv : (border V).natDegree = 42)
    (hd : Bound (dir 1 1) (delta v 28 U V) 55)
    (ht : entry (delta v 28 U V) 29 26 ≠ 0) :
    Cusp.Short (border (move z 1 1 14 U)) (border (move z 1 1 21 V)) 7 := by
  have hh := h.remainder_degree g hne hd ht
  refine ⟨by decide,move_degree (a := 1) (b := 1) h.first (by decide) (by decide) h.order
    (by decide) rfl,h.right_degree g hne hv,v,border (move z 1 1 42 (delta v 28 U V)),?_,
    by omega,by omega⟩
  rw [h.read]
  simp [delta]

end Window

end J2.SixPair
