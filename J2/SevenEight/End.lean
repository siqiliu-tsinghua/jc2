module

public import J2.SevenEight.Rows
public import J2.SevenEight.Missing
public import J2.SevenEight.Tails

/-! # The cubic orbit at ratio seven to eight is impossible -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open Check

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}
    {σ : ℕ → K}

def mark : Index → ℕ
  | .inl i => label (201+i.val)
  | .inr (q,i,j) => (grid (if q then 8 else 7) (i.val+1) j.val).1

theorem read_grid (h : Represents σ (grid e) P) (i j : ℕ) :
    value σ (grid e i j).1 = entry P i j := by
  rw [← h i j]
  unfold grid
  split_ifs <;> simp [value]

theorem Frame.read (h : Frame P Q a u v w b c t) (i : Index) :
    value (inputs P Q a u v w b c t) (mark i) = coord P Q u v w b c t i := by
  rcases i with i|⟨(_|_),i,j⟩
  · exact read_param i
  · exact read_grid h.grids.1 _ _
  exact read_grid h.grids.2 _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ i : Index, Packed.cleared Layers.tails (mark i) = true := by
  rintro (i|⟨q,i,j⟩)
  · exact (by decide +kernel : ∀ i : Fin 6, Packed.cleared Layers.tails (mark (.inl i)) = true) i
  exact (by decide +kernel : ∀ q : Bool, ∀ i : Fin 8, ∀ j : Fin 9,
    Packed.cleared Layers.tails (mark (.inr (q,i,j))) = true) q i j

theorem Reduced.impossible [CharP K 47] (h : Reduced P Q a u v w b c t)
    (ha : entry P 0 6 = 1) : False := by
  have hb := Layers.all_rows h.angle ((read_p 0 6 (by decide) (by decide)).trans ha)
    ((read_p 0 2 (by decide) (by decide)).trans_ne h.corner) h.equations
  obtain ⟨i,hi⟩ := h.live
  exact hi ((h.read i).symm.trans (hb.cleared (checked i)))

theorem Reduced.exclude [CharP K 47] (h : Reduced P Q a u v w b c t) : False := by
  have hn := Corner.first_ne h.angle ((read_p 0 2 (by decide) (by decide)).trans_ne h.corner)
  rw [read_p 0 6 (by decide) (by decide)] at hn
  apply (h.change (inv_ne_zero hn)).impossible
  rw [entry_dilate,pow_zero,one_mul,inv_inv]
  field_simp

theorem exclude [CharZero K] [IsAlgClosed K] (g : Branch P Q H z 40 7 8 30 10 10 3 10 7 3) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := reduce g
  exact h.exclude

end J2.SevenEight
