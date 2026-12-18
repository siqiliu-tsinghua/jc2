module

public import J2.Eightfold.Link
public import J2.Path.Column
public import J2.Residue.FirstIndex
public import J2.Residue.Passage

/-! # Propagating the octuple residue through slopes eleven, six and three -/

@[expose] public section
noncomputable section
namespace J2.Eight378
open Polynomial Poles Residue
open scoped Classical

open Eightfold
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {L G : Plane K} {v : K} {i : ℕ}

theorem middle (s : PositiveSide P Q L 2 3 126 42 12 24 9 6 1 3 30 5)
    (hv : AtIndex (columnAt 6 60 P) (columnAt 6 90 Q) 24 320 i v) (hi : i ≤ 33) :
    Value (columnAt 6 60 P) (columnAt 6 90 Q) 18 320 i v := by
  obtain ⟨B,W,hw,rfl⟩ := hv
  obtain ⟨a,_,ha,_,h₁,_⟩ := s.powers
  have hp := s.first.bound
  have hq := s.second.bound
  rw [Nat.cast_one] at hp hq h₁
  obtain ⟨hn,hd,h₀⟩ := hp.column_base s.col_ne s.col_degree s.col_zero ha h₁
  have h₀' := (hw.full_order (by decide) hn hd 0).trans h₀
  have hs := columnAt_source hp hq s.minimal.keller (c := 5) rfl (by decide)
  exact s.select one_ne_zero one_ne_zero (by rw [map_one,one_mul]; rfl)
    (by rw [map_one,one_mul]; rfl) hw h₀' hs (by decide) (by decide) hi (by decide)
    (by norm_num; omega) (SideVanish.light (by decide))

theorem last (g : Branch P Q H z 126 2 3 24 9 3 1 3 2 8)
    (hv : AtIndex (columnAt 3 6 P) (columnAt 3 9 Q) 18 30 i v) (hi : i ≤ 3) :
    (v = 0 ↔ i < 3) := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g
  change Face 2 3 3 2 9 (MvPolynomial.C a * columnAt 3 6 P)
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

theorem passage (g : Branch P Q H z 126 2 3 24 9 3 1 3 2 8)
    (s : PositiveSide P Q L 2 3 126 42 12 24 9 6 1 3 30 5)
    (t : PositiveSide P Q G 2 3 126 108 18 42 12 11 1 6 90 10)
    (hv : Value (columnAt 11 180 P) (columnAt 11 270 Q) 24 900 i v) (hi : i ≤ 98) :
    (v = 0 ↔ i < 98) := by
  have hp : Bound (mixed 11 1) P (↑(180:ℕ)) := t.first.bound
  have hq : Bound (mixed 11 1) Q (↑(270:ℕ)) := t.second.bound
  have hp' : Bound (mixed 6 1) P (↑(60:ℕ)) := s.first.bound
  have hq' : Bound (mixed 6 1) Q (↑(90:ℕ)) := s.second.bound
  obtain ⟨h₁,h₂⟩ := hp.column_between hp' (a := 5) (k := 24) rfl (by decide)
  obtain ⟨h₃,h₄⟩ := hq.column_between hq' (a := 5) (k := 36) rfl (by decide)
  by_cases h : i < 65
  · exact iff_of_true (hv.early (by decide) (by decide) (by decide) h₁ h₃
      (by norm_num; omega) (by decide)) (by omega)
  have hu := hv.next (by decide) (by decide) (by decide) h₁ h₃
    (j := i-65) (M := 320) (by norm_num; omega) (by decide)
  rw [Nat.cast_one,h₂,h₄] at hu
  have hd := middle s hu (by omega)
  have hp'' : Bound (mixed 3 1) P (↑(6:ℕ)) := g.leading_left.bound
  have hq'' : Bound (mixed 3 1) Q (↑(9:ℕ)) := g.leading_right.bound
  obtain ⟨h₅,h₆⟩ := hp'.column_between hp'' (a := 3) (k := 18) rfl (by decide)
  obtain ⟨h₇,h₈⟩ := hq'.column_between hq'' (a := 3) (k := 27) rfl (by decide)
  by_cases hl : i < 95
  · exact iff_of_true (hd.early (by decide) (by decide) (by decide) h₅ h₇
      (by norm_num; omega) (by decide)) (by omega)
  have hw := hd.next (by decide) (by decide) (by decide) h₅ h₇
    (j := i-95) (M := 30) (by norm_num; omega) (by decide)
  rw [Nat.cast_one,h₆,h₈] at hw
  exact (last g hw (by omega)).trans (by omega)

end J2.Eight378
