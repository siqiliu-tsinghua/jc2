module

public import J2.Sixfold392.Final

/-! # Elimination for the ratio six to seven -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

variable {p q : Cell → K}

theorem Killed.more {m : Mask} {s : Bool × Cell} (h : Killed m p q)
    (hz : (if s.1 then p else q) s.2 = 0) : Killed (s::m) p q := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hm
  · exact hz
  · exact h _ hm

variable [CharZero K]

theorem Equations.impossible (h : Equations a b c d t J p q) : False := by
  have ha := h.an
  have l0 : Killed m0 p q := by simp [Killed,m0]
  have l1 : Killed m1 p q := by
    apply Killed.more (s := ⟨false,⟨10,4,true⟩⟩) l0
    exact (mul_eq_zero.mp (cell1 h l0)).resolve_left (by exact mul_ne_zero (by norm_num) ha)
  have l2 : Killed m2 p q := by
    apply Killed.more (s := ⟨false,⟨13,3,true⟩⟩) l1
    exact (mul_eq_zero.mp (cell2 h l1)).resolve_left (by norm_num)
  have l3 : Killed m3 p q := by
    apply Killed.more (s := ⟨false,⟨14,3,true⟩⟩) l2
    exact (mul_eq_zero.mp (cell3 h l2)).resolve_left (by exact mul_ne_zero (by norm_num) ha)
  have l4 : Killed m4 p q := by
    apply Killed.more (s := ⟨false,⟨16,2,true⟩⟩) l3
    exact (mul_eq_zero.mp (cell4 h l3)).resolve_left (by norm_num)
  have l5 : Killed m5 p q := by
    apply Killed.more (s := ⟨false,⟨17,2,true⟩⟩) l4
    exact (mul_eq_zero.mp (cell5 h l4)).resolve_left (by norm_num)
  have he := (mul_eq_zero.mp (cell6 h l5)).resolve_left (mul_ne_zero (by norm_num) ha)
  have l6 : Killed m6 p q := by
    apply Killed.more (s := ⟨false,⟨19,2,false⟩⟩) l5
    have hh := cell7 h l5
    rw [he] at hh
    change q ⟨19,2,false⟩ = 0
    apply mul_left_cancel₀ (show (24:K) ≠ 0 by norm_num)
    linear_combination -hh
  have l7 : Killed m7 p q := by
    apply Killed.more (s := ⟨false,⟨19,1,true⟩⟩) l6
    exact (mul_eq_zero.mp (cell8 h l6)).resolve_left (by norm_num)
  have hn : p ⟨19,0,true⟩ ≠ 0 := by
    intro hz
    exact h.jn (by rw [← cell9 h l7,hz]; ring)
  have l8 : Killed m8 p q := by
    apply Killed.more (s := ⟨true,⟨16,1,true⟩⟩) l7
    exact (mul_eq_zero.mp (cell10 h l7)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l9 : Killed m9 p q := by
    apply Killed.more (s := ⟨true,⟨13,2,true⟩⟩) l8
    exact (mul_eq_zero.mp (cell11 h l8)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l10 : Killed m10 p q := by
    apply Killed.more (s := ⟨true,⟨10,3,true⟩⟩) l9
    exact (mul_eq_zero.mp (cell12 h l9)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l11 : Killed m11 p q := by
    apply Killed.more (s := ⟨true,⟨14,2,true⟩⟩) l10
    exact (mul_eq_zero.mp (cell13 h l10)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l12 : Killed m12 p q := by
    apply Killed.more (s := ⟨true,⟨17,1,true⟩⟩) l11
    exact (mul_eq_zero.mp (cell14 h l11)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l13 : Killed m13 p q := by
    apply Killed.more (s := ⟨false,⟨18,2,true⟩⟩) l12
    exact (mul_eq_zero.mp (cell15 h l12)).resolve_left (by exact mul_ne_zero (by norm_num) ha)
  have l14 : Killed m14 p q := by
    apply Killed.more (s := ⟨true,⟨18,1,true⟩⟩) l13
    exact (mul_eq_zero.mp (cell16 h l13)).resolve_left (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hn)
  have l15 : Killed m15 p q := by
    apply Killed.more (s := ⟨false,⟨20,1,true⟩⟩) l14
    exact (mul_eq_zero.mp (cell17 h l14)).resolve_left (by norm_num)
  have l16 : Killed m16 p q := by
    apply Killed.more (s := ⟨false,⟨21,1,true⟩⟩) l15
    exact (mul_eq_zero.mp (cell18 h l15)).resolve_left (by norm_num)
  have l17 : Killed m17 p q := by
    apply Killed.more (s := ⟨false,⟨22,1,true⟩⟩) l16
    exact (mul_eq_zero.mp (cell19 h l16)).resolve_left (by exact mul_ne_zero (by norm_num) ha)
  have l18 : Killed m18 p q := by
    apply Killed.more (s := ⟨false,⟨23,1,false⟩⟩) l17
    exact (mul_eq_zero.mp (cell20 h l17)).resolve_left (by norm_num)
  have l19 : Killed m19 p q := by
    apply Killed.more (s := ⟨false,⟨23,0,true⟩⟩) l18
    exact (mul_eq_zero.mp (cell21 h l18)).resolve_left (by norm_num)
  have l20 : Killed m20 p q := by
    apply Killed.more (s := ⟨false,⟨24,0,true⟩⟩) l19
    exact (mul_eq_zero.mp (cell22 h l19)).resolve_left (by norm_num)
  have l21 : Killed m21 p q := by
    apply Killed.more (s := ⟨false,⟨25,0,true⟩⟩) l20
    exact (mul_eq_zero.mp (cell23 h l20)).resolve_left (by norm_num)
  have l22 : Killed m22 p q := by
    apply Killed.more (s := ⟨false,⟨26,0,true⟩⟩) l21
    exact (mul_eq_zero.mp (cell24 h l21)).resolve_left (by exact mul_ne_zero (by norm_num) ha)
  have hit := (mul_eq_zero.mp (cell25 h l22)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hn)
  have eq := (mul_eq_zero.mp (cell26 h l22)).resolve_left (mul_ne_zero (by norm_num) hn)
  have last := cell27 h l22
  rw [hit] at last
  have hi : a*p ⟨19,1,false⟩ = -p ⟨19,0,true⟩ := eq_neg_of_add_eq_zero_left eq
  have hs : p ⟨19,1,false⟩ ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hi
    exact neg_ne_zero.mpr hn hi.symm
  rw [hi] at last
  exact mul_ne_zero (mul_ne_zero (show (126:K) ≠ 0 by norm_num) hs) hn
    (by linear_combination last)

theorem _root_.J2.ThreeNinetyFive.track7 [IsAlgClosed K]
    (g : Routed P Q H z 6 7 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := input6 g.toBranch
  obtain ⟨_,_,_,h₁⟩ := h.table
  obtain ⟨_,_,_,_,_,_,h₂⟩ := h₁.system
  obtain ⟨_,_,_,h₃⟩ := h₂.equations
  exact h₃.impossible


end J2.Sixfold392
