module

public import J2.Residue.DeepSharp

/-! # Following a nonzero value to a child on a specified face -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] 

variable [IsAlgClosed K] {P Q : Plane K} {E F m n i a b N : ℕ} {c : ℤ} {v : K}

omit [CharZero K] in
theorem Value.at_child (h : Value P Q m N i v) (hv : v ≠ 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hi : b*i+a*(m-1) < n) (hn : a*m+n ≤ b*N) :
    ∃ (w : K) (k : ℕ) (u : K), 0 < k ∧ k ≤ m ∧
      (border (reindex (inward a b) (-((a:ℤ)*m)) 1 P)).rootMultiplicity w = k ∧ u ≠ 0 ∧
      Value (center w (reindex (inward a b) (-((a:ℤ)*m)) 1 P))
        (center w (zoom a b Q)) k n (b*i+a*(m-1)) u := by
  obtain ⟨B,R,hr,he,hi'⟩ := h
  have hw := hr.zoom hm he ha hb hp hn
  obtain ⟨w,k,U,W,hk,hl,hw',hc,hb',hn'⟩ := hw.pole hm hi (by rw [entry_zoom a hb,hi']; exact hv)
  exact ⟨w,k,_,hk,hl,hw',hn',U,W,hc,hb',rfl⟩

theorem Value.lower (h : Value P Q m N i v) (hv : v ≠ 0)
    (hm : 0 < m) (hj : PowerSource P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*m := by
  obtain ⟨B,R,hr,he,rfl⟩ := h
  exact hr.power_weight hm he hi hv hj hc

theorem Value.delay (h : Value P Q m N i v) (hv : v ≠ 0)
    (hm : 0 < m) (hj : PowerSource P Q E F c) (hc : c*m ≤ E)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m ≤ b*E)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hi : b*i+a*(m-1)+2*(b*E-a*m) < n) (hn : a*m+n ≤ b*N) :
    ∃ (w : K) (k : ℕ), 0 < k ∧ k ≤ m ∧
      (border (reindex (inward a b) (-((a:ℤ)*m)) 1 P)).rootMultiplicity w = k ∧
      (↑(b*E-a*m:ℕ):ℤ) ≤ ((↑(b*E-a*m:ℕ):ℤ)+↑(b*i+a*(m-1):ℕ)-↑(b*F:ℕ))*k := by
  obtain ⟨w,k,u,hk,hl',hw,hu,ht⟩ := h.at_child hv hm ha hb hp (by omega : b*i+a*(m-1) < n) hn
  have hs := (hj.change (by simpa using less_count hc hm) hl hp).centered w
  exact ⟨w,k,hk,hl',hw,ht.lower hu hk hs (less_count (shift_excess hc hl) hl') hi⟩

end J2.Residue
