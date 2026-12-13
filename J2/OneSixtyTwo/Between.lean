module

public import J2.Path.Passage
public import J2.OneFortyFour.Column

/-! # The isolated contribution at the single eightfold center -/

@[expose] public section
namespace J2.OneSixtyTwo
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H U : Plane K}
  {z : K} {l : ℕ}

theorem exclude_pair (h : Branch P Q H z 54 2 3 24 9 3 1 3 2 8)
    (s : PositiveSide P Q U 2 3 54 42 12 24 9 6 1 l 30 5) : False := by
  have ht := s.zero_gap s.col_zero (i := 33) (N := 165) (γ := 7) (E := 108) (F := 162) (j := 58)
      rfl rfl (by decide) (by decide) (by decide) rfl rfl (by decide) rfl
      (by decide) (by decide) (by decide) (by decide)
  change Vanishes (columnAt 6 60 P) (columnAt 6 90 Q) 18 165 33 at ht
  have hu : Bound (mixed 6 1) P (↑(60:ℕ)) := s.first.bound
  have hv : Bound (mixed 6 1) Q (↑(90:ℕ)) := s.second.bound
  have hp : Bound (mixed 3 1) P (↑(6:ℕ)) := h.leading_left.bound
  have hq : Bound (mixed 3 1) Q (↑(9:ℕ)) := h.leading_right.bound
  obtain ⟨hp',hu'⟩ := hu.column_between hp (a := 3) (k := 18) rfl rfl
  obtain ⟨hq',hv'⟩ := hv.column_between hq (a := 3) (k := 27) rfl rfl
  obtain ⟨B,R,hw,hr⟩ := ht.through (M := 30) (a := 3) (b := 1) (n := 81)
    (by decide) (by decide) (by decide) hp' hq'
    (by decide : 3*18+(81+30) ≤ 1*165) (j := 3) rfl
  change Piece _ (reindex _ (-((↑(3:ℕ):ℤ)*↑(27:ℕ))) 1 _) _ _ _ _ at hw
  rw [Nat.cast_one,hu',hv'] at hw
  obtain ⟨_,_,t,hb,he⟩ := h.column_focus (i := 3) (N := 30) hw hr (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨J,hn,hj⟩ := h.col_chart.equation
  exact OneFortyFour.strong h.col_chart hj hn t hb he

end J2.OneSixtyTwo
