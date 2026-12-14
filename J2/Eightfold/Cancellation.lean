module

public import J2.Eightfold.Sum
public import J2.Eightfold.Opposite

/-! # Cancellation enforces an opposite pair on the mother chart -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R T : Plane K} {f : Polynomial K} {J a : K} {B m n : ℕ}

theorem chart_of_cancel (h : Face 2 3 3 2 B P Q f J) (hw : Piece P Q T R (2*B) 30)
    (hborder : border T = border P) (hd : B = 16+m) (hm : m ≤ 8) (hn : m+3*n=26)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ha : f.rootMultiplicity a = 8) (he : entry R 3 (2*B-1) = 0) :
    ∃ M G : Polynomial K, Mother.Chart m n M G ∧ Angle.Opposite (M.coeff m) 1 := by
  have ha' : a ≠ 0 := by rintro rfl; omega
  have hz' := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
  by_cases hs : ∀ z : K, z ≠ a → f.rootMultiplicity z ≤ 1
  · obtain ⟨w,hw,hv⟩ := sum_law h hw hborder (xs := [a]) hz' (by simp [Ne.symm ha'])
      (by simpa using ha) (by simpa using hs)
    simp at hw
    rw [← hw] at he
    exact ((hv a (by simp)).nonzero (mul_ne_zero (by norm_num) h.jn) he).elim
  push Not at hs
  obtain ⟨b,hne,hb⟩ := hs
  have hb' : b ≠ 0 := by rintro rfl; omega
  have ht := (ho b).resolve_left (by omega)
  have hl : ∀ z : K, z ∉ [a,b] → f.rootMultiplicity z ≤ 1 := by
    intro z hm
    simp at hm
    by_cases hu : z = 0
    · subst z; omega
    obtain ⟨L,he,hn⟩ := order_factor h.monic.ne_zero 0
    rw [hz,pow_one,map_zero,sub_zero] at he
    have hl : L ≠ 0 := by intro hh; simp [hh] at hn
    have hi (t : K) (hs : t ≠ 0) : f.rootMultiplicity t = L.rootMultiplicity t := by
      rw [he,rootMultiplicity_mul (mul_ne_zero X_ne_zero hl),
        rootMultiplicity_eq_zero (by simp [IsRoot,hs]),zero_add]
    have hb := three_orders hl hm.1 hm.2 hne.symm
    rw [← hi _ hu,← hi _ ha',← hi _ hb'] at hb
    have hd' := h.degree
    rw [he,natDegree_mul X_ne_zero hl,natDegree_X] at hd'
    rcases ho z with hv|hv <;> omega
  obtain ⟨w,hw,hv⟩ := sum_law h hw hborder (xs := [a,b]) hz'
    (by simp [Ne.symm ha',Ne.symm hb',Ne.symm hne])
    (by simp [ha,ht]) hl
  rw [he] at hw
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hw
  have hb'' := hv b (by simp)
  rw [show w b = -w a by linear_combination hw] at hb''
  obtain ⟨S,hs⟩ := h.clock
  exact Mother.opposite_pair hs h.monic (h.degree.trans hd) hm hn hz ho hne.symm ha ht
    ((hv a (by simp)).opposite (mul_ne_zero (by norm_num) h.jn) hb'')

end J2.Eightfold
