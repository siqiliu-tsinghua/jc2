module

public import J2.Residue.AllRoots
public import J2.Residue.Weight

/-! # Residues supported at a single heavy root by the weight inequality -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q B R : Plane K} {f : Polynomial K} {xs : List K}
  {w : K} {r m N i E F : ℕ} {c : ℤ}

/-- Outside the distinguished center, strict failure of the pole weight bound
forces the entire residue to concentrate at the distinguished center. -/
theorem Piece.isolate_power (h : Piece P Q B R (r*m) N)
    (hb : border B = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i+2*E < N) (hs : (w::xs).Nodup)
    (hl : ∀ z ∈ w::xs, 0 < f.rootMultiplicity z)
    (ht : ((w::xs).map (fun z => f.rootMultiplicity z)).sum = m)
    (hj : PowerSource P Q E F c)
    (hw : ∀ z ∈ xs, c*↑(r*f.rootMultiplicity z:ℕ) ≤ E ∧
      ((E:ℤ)+i-F)*↑(r*f.rootMultiplicity z:ℕ) < E) :
    Value (center w P) (center w Q) (r*f.rootMultiplicity w) N i (entry R i (r*m-1)) := by
  obtain ⟨v,hv,hval⟩ := h.all_roots (i := i) hb hf hd hr hm (by omega) hs hl ht
  have he : (xs.map v).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,hh,h₀,he⟩ := hval z (List.mem_cons_of_mem _ hz)
    have hk := Nat.mul_pos hr (hl z (List.mem_cons_of_mem _ hz))
    rw [← he]
    by_contra hn
    exact (hw z hz).2.not_ge (hh.power_weight hk h₀ hi hn (hj.centered z) (hw z hz).1)
  rw [List.map_cons,List.sum_cons,he,add_zero] at hv
  rw [← hv]
  exact hval w (List.mem_cons_self ..)

end J2.Residue
