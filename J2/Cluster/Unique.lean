module

public import J2.Cluster.Tree
public import J2.Sixfold.Shift

/-! # A unique first split carrying the index of the parent column -/

@[expose] public section
noncomputable section
namespace J2.Cluster
open Polynomial Residue Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {z w : K} {f : Polynomial K}
  {r s D c n k a b d e j : ℕ} {l : List ℕ}

theorem parent_of_order (hr : 0 < r) (hf : f ≠ 0) (hp : border P = f^r)
    (hw : f.rootMultiplicity w ∣ n) (z : K) : Parent (center z P) r D n := by
  intro d e _ h
  have hh := h (w-z)
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hf
  rw [border_center,hp,pow_comp,order_pow hn,order_comp hf (by simp),
    eval_add,eval_X,eval_C,sub_add_cancel] at hh
  exact (cancel_step hr hh).trans (Nat.mul_dvd_mul_left e hw)

/-- For a slope at most one no positive integral translation can occur
before the first split. Keep both the actual column and its orbit data. -/
theorem unique_split [CharZero K] [IsAlgClosed K]
    (h : Chart P Q r s D c k) (hn : Parent P r D n)
    (ht : Sieve.gridEnd r s D c 0 1 k = false)
    (hs : live r s D c n 0 1 k = [⟨a,b,d,e,j,l⟩]) (ha : a ≤ b) :
    ∃ (H : Plane K) (L : Polynomial K), Tie P Q r s k a b ∧ Cut r s D c k a b d e ∧
      Split P Q H r s k a b ∧ (col H).rootMultiplicity 0 = j ∧
      Orbits (GD.unitLeading (col H)) L b j ∧ masses L = l := by
  obtain ⟨U,V,a',b',d',e',path,h',t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by simp [ht])
  obtain ⟨L,ho,hL⟩ := split h' (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [hs,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hL
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t ha
  exact ⟨H,L,t,u,g,rfl,ho,rfl⟩

end J2.Cluster
