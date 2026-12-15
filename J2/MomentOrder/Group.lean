module

public import J2.MomentOrder.Sparse

/-! # Separating a single heavy multiplicity class from all lighter roots -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : K[X]}
    {m n k d p q i j N E F γ E' F' : ℕ} {c : ℤ} {v z : K}

open scoped Classical
open Poles

variable [IsAlgClosed K]

theorem group_bound (f : K[X]) (k : ℕ) :
    (group f k).card*k ≤ f.natDegree := by
  have ht := Finset.sum_le_sum_of_subset (f := fun t => f.rootMultiplicity t)
    (show group f k ⊆ f.roots.toFinset from Finset.filter_subset _ _)
  rw [GD.degree_sum] at ht
  refine le_trans ?_ ht
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2.ge

theorem group_lt (hn : f ≠ 0) (hz : 0 < f.rootMultiplicity z)
    (hk : f.rootMultiplicity z ≠ k) : (group f k).card*k < f.natDegree := by
  have he : z ∉ group f k := fun h => hk (Finset.mem_filter.mp h).2
  have ht := Finset.sum_le_sum_of_subset (f := fun t => f.rootMultiplicity t)
    (show insert z (group f k) ⊆ f.roots.toFinset from
      Finset.insert_subset ((GD.root_mem hn).mpr hz) (Finset.filter_subset _ _))
  rw [GD.degree_sum,Finset.sum_insert he] at ht
  refine lt_of_lt_of_le ?_ ht
  rw [← smul_eq_mul,← Finset.sum_const]
  exact lt_of_le_of_lt (Finset.sum_le_sum fun t h => (Finset.mem_filter.mp h).2.ge)
    (Nat.lt_add_of_pos_left hz)

variable [CharZero K]

theorem light (hs : PowerSource P Q E F c) (hi : i+2*E < N)
    {l : ℕ} (hc : c*l ≤ E) (hh : ((E:ℤ)+i-F)*l < E) (hk : 0 < k) (hl : k ≤ l)
    {W : Plane K} (hv : Value P (W*Q) k N i v) : v = 0 := by
  obtain ⟨B,R,hr,hb,he⟩ := hv
  by_contra hn
  have ht := hr.power_weight hk hb hi (he.trans_ne hn) (E := E) (F := F)
    (c := c) (by
      obtain ⟨U,d,p,hd,rfl,hU⟩ := hs
      exact ⟨U,d,p,dvd_mul_of_dvd_right hd _,rfl,hU⟩) (less_count hc hl)
  rcases le_total ((E:ℤ)+i-F) 0 with hw|hw
  · have hx : (E:ℤ)+i-F = 0 := by
      by_contra he
      have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hw he) (by omega : 0 < (k:ℤ))
      omega
    rw [hx,zero_mul] at ht hh
    omega
  exact hh.not_ge (ht.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) hw))

theorem sparse_heavy {r w l a : ℕ} (hb : border P = f^r) (hn : f ≠ 0)
    (hr : 0 < r) (hs : PowerSource P Q E F c)
    (hcard : (group f k).card ≤ l) (hmass : ∀ t, f.rootMultiplicity t ≤ a ∨ f.rootMultiplicity t = k)
    (hi : w = 0 ∨ F*m+l*w*E < i*m+E*m) (ht : i+2*E < N)
    (hc : c*↑(r*a:ℕ) ≤ E) (hh : ((E:ℤ)+i-F)*↑(r*a:ℕ) < E)
    (hw : ∀ t : K, f.rootMultiplicity t = k → ∀ q v, w ≤ q →
      Value (center t P) (y K^q*center t Q) (r*k) N i v → v = 0) :
    Sparse P Q m N E F i := by
  refine sparse_group hb hn hcard hi ?_
  intro t he q v hq hv
  rcases hmass t with ha|ha
  · exact light (hs.centered t) ht hc hh (Nat.mul_pos hr he) (Nat.mul_le_mul_left r ha) hv
  rw [ha] at hv
  exact hw t ha _ _ (hq ha) hv

end J2.MomentOrder
