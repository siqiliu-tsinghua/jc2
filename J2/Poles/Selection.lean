module

public import J2.Cluster.Tree
public import J2.Poles.Split

/-! # Locating a nonzero contribution among the remaining factors

The bound for a light root and the recursive test for a heavy root use
the same multiplicity in the original column, even after other parts
of the residue have been removed.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Poles.Data
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R B T : Plane K}
  {J z : K} {f g : Polynomial K} {r s D c M γ k N i m : ℕ} {l : List ℕ}

theorem tree (h : Data r s D c M γ P Q R f J) (hz : f.rootMultiplicity z = k)
    (hk : D < c*k) (hl : ∀ i ∈ l, ∃ a, f.rootMultiplicity a = i) :
    Cluster.tree r s k D c (GD.common D l) 0 1 k = true := by
  apply Cluster.check (h.chart hz hk) _ (grid_one _) (grid_one _) le_rfl
  apply Cluster.index h.monic.ne_zero (by have := h.left; omega) one_ne_zero z _ hl
  rw [border_center,h.first,pow_comp,map_one,one_mul]

theorem select (h : Data r s D c M γ P Q R f J) (hl : ∀ i ∈ l, ∃ a, f.rootMultiplicity a = i)
    (hp : Piece P Q B T (r*m) N) (hb : border B = g^r) (hg : g ≠ 0)
    (hm : 0 < r*m) (hi : i+2*(r*D) < N) (hv : entry T i (r*m-1) ≠ 0) :
    ∃ z : K, let k := g.rootMultiplicity z
      0 < k ∧ k ≤ m ∧ f.rootMultiplicity z = k ∧
      ((D < c*k ∧ Cluster.tree r s k D c (GD.common D l) 0 1 k = true) ∨
       (c*k ≤ D ∧ (↑(r*D:ℕ):ℤ) ≤ (↑(r*D:ℕ)+i-↑(s*D:ℕ))*(r*k:ℕ))) := by
  obtain ⟨w,n,U,W,hn,hle,hg',hf',hw,hb',he⟩ := hp.local_pole hm (by omega : i < N) hv
  rw [hb,order_pow hg] at hg'
  rw [h.first,order_pow h.monic.ne_zero] at hf'
  have hr : 0 < r := by have := h.left; omega
  have ht := Nat.mul_left_cancel hr (hf'.trans hg'.symm)
  refine ⟨w,Nat.pos_of_mul_pos_left (by omega : 0 < r*g.rootMultiplicity w),
    Nat.le_of_mul_le_mul_left (by omega : r*g.rootMultiplicity w ≤ r*m) hr,ht,?_⟩
  rcases lt_or_ge D (c*g.rootMultiplicity w) with ha|ha
  · exact .inl ⟨ha,h.tree ht ha hl⟩
  refine .inr ⟨ha,?_⟩
  rw [hg']
  apply hw.weight hn hb' hi he (h.source.centered w)
  rw [← hg']
  exact_mod_cast (show c*(r*g.rootMultiplicity w) ≤ r*D from
    (mul_left_comm _ _ _).trans_le (Nat.mul_le_mul_left r ha))

end J2.Poles.Data
