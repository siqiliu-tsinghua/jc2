module

public import J2.Eightfold.Link
public import J2.Path.Column
public import J2.Residue.FirstIndex
public import J2.Residue.Passage

/-! # Tracing the residue through slopes seven, four and three -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Eightfold
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {L G : Plane K} {v : K} {i : ℕ}

theorem middle (s : PositiveSide P Q L 2 3 120 54 18 42 15 4 1 3 18 3)
    (hv : AtIndex (columnAt 4 36 P) (columnAt 4 54 Q) 36 200 i v) (hi : i ≤ 19) :
    Value (columnAt 4 36 P) (columnAt 4 54 Q) 30 200 i v := by
  obtain ⟨B,W,hw,rfl⟩ := hv
  obtain ⟨a,_,ha,_,h₁,_⟩ := s.powers
  have hp := s.first.bound
  have hq := s.second.bound
  rw [Nat.cast_one] at hp hq h₁
  obtain ⟨hn,hd,h₀⟩ := hp.column_base s.col_ne s.col_degree s.col_zero ha h₁
  have h₀' := (hw.full_order (by decide) hn hd 0).trans h₀
  have hs := columnAt_source hp hq s.minimal.keller (c := 3) rfl (by decide)
  exact s.select one_ne_zero one_ne_zero (by rw [map_one,one_mul]; rfl)
    (by rw [map_one,one_mul]; rfl) hw h₀' hs (by decide) (by decide) hi (by decide)
    (by norm_num; omega) (SideVanish.light (by decide))

theorem last (g : Branch P Q H z 120 2 3 42 15 3 1 3 2 8)
    (hv : AtIndex (columnAt 3 6 P) (columnAt 3 9 Q) 30 30 i v) (hi : i ≤ 3) :
    (v = 0 ↔ i < 3) := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  change Face 2 3 3 2 15 (MvPolynomial.C a * columnAt 3 6 P)
    (MvPolynomial.C b * columnAt 3 9 Q) (GD.unitLeading (col H)) J at hf
  obtain ⟨B,W,hw,he⟩ := hv.scale ha b
  have ht : border B = border (MvPolynomial.C a*columnAt 3 6 P) := by
    apply hw.border_of_degree (by decide) _ _ (one_ne_zero : (1:K) ≠ 0) (by rw [map_one,one_mul])
    · rw [show border _ = _ from hf.first]
      exact hf.monic.pow _
    rw [show border _ = _ from hf.first,natDegree_pow,hf.degree]
  have hm := mark g (by decide) (by decide) (by decide +kernel)
  constructor
  · intro h
    by_contra! hn
    have hl : i = 3 := by omega
    rw [hl,h,mul_zero] at he
    exact third hf hm hw ht he
  intro hl
  rw [earlier hf hm hw hl] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (div_ne_zero hb ha)

theorem passage (g : Branch P Q H z 120 2 3 42 15 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 120 54 18 42 15 4 1 3 18 3)
    (t : PositiveSide P Q G 2 3 120 96 24 54 18 7 1 6 72 6)
    (hv : Value (columnAt 7 144 P) (columnAt 7 216 Q) 36 600 i v) (hi : i ≤ 76) :
    (v = 0 ↔ i < 76) := by
  have hp : Bound (mixed 7 1) P (↑(144:ℕ)) := t.first.bound
  have hq : Bound (mixed 7 1) Q (↑(216:ℕ)) := t.second.bound
  have hp' : Bound (mixed 4 1) P (↑(36:ℕ)) := s.first.bound
  have hq' : Bound (mixed 4 1) Q (↑(54:ℕ)) := s.second.bound
  obtain ⟨h₁,h₂⟩ := hp.column_between hp' (a := 3) (k := 36) rfl (by decide)
  obtain ⟨h₃,h₄⟩ := hq.column_between hq' (a := 3) (k := 54) rfl (by decide)
  by_cases h : i < 57
  · exact iff_of_true (hv.early (by decide) (by decide) (by decide) h₁ h₃
      (by norm_num; omega) (by decide)) (by omega)
  have hu := hv.next (by decide) (by decide) (by decide) h₁ h₃
    (j := i-57) (M := 200) (by norm_num; omega) (by decide)
  rw [Nat.cast_one,h₂,h₄] at hu
  have hd := middle s hu (by omega)
  have hp'' : Bound (mixed 3 1) P (↑(6:ℕ)) := g.leading_left.bound
  have hq'' : Bound (mixed 3 1) Q (↑(9:ℕ)) := g.leading_right.bound
  obtain ⟨h₅,h₆⟩ := hp'.column_between hp'' (a := 1) (k := 30) rfl (by decide)
  obtain ⟨h₇,h₈⟩ := hq'.column_between hq'' (a := 1) (k := 45) rfl (by decide)
  by_cases hl : i < 73
  · exact iff_of_true (hd.early (by decide) (by decide) (by decide) h₅ h₇
      (by norm_num; omega) (by decide)) (by omega)
  have hw := hd.next (by decide) (by decide) (by decide) h₅ h₇
    (j := i-73) (M := 30) (by norm_num; omega) (by decide)
  rw [Nat.cast_one] at h₆ h₈
  rw [Nat.cast_one,h₆,h₈] at hw
  exact (last g hw (by omega)).trans (by omega)

end J2.Eight360
