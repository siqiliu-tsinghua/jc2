module

public import J2.OneForty.Positions
public import J2.Cover.Probe

/-! # The two translations preceding the 11/5 cut -/

@[expose] public section
noncomputable section
namespace J2.OneForty
open MvPolynomial Cover

variable {K : Type*} [Field K] {P Q U V : Plane K} {a t b z J : K}
  {f : Polynomial K} {l e : ℕ}

def near (a t b : K) := subst (x K) (y K+C a+C t*x K+C b*x K^2)

def Low (P : Plane K) (e : ℕ) := Bound (inward 11 5) P (-(11*(↑(e*3:ℕ):ℤ)))

theorem Low.shift (h : Low P e) (hl : 3 ≤ l) (z : K) :
    Low (subst (x K) (shiftY l z) P) e :=
  Bound.subst h (bound_x _ _) (bound_shiftY (by simp; omega) z)

theorem Low.undo (h : Low (near 0 t b (subst (x K) (shiftY l z) P)) e) (hl : 0 < l) :
    Low (near 0 (if l = 1 then t+z else t) (if l = 2 then b+z else b) P) e := by
  by_cases h₁ : l = 1
  · subst l
    have he : near 0 t b (subst (x K) (shiftY 1 z) P) = near 0 (t+z) b P := by
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
      congr 2; ring
    rw [he] at h; simpa using h
  rw [ite_eq_right h₁]
  by_cases h₂ : l = 2
  · subst l
    simpa [near,shiftY,subst_subst,add_mul,add_assoc] using h
  rw [ite_eq_right h₂]
  have ht := h.shift (l := l) (by omega) (-z)
  have he : subst (x K) (shiftY l (-z)) (near 0 t b (subst (x K) (shiftY l z) P)) =
      near 0 t b P := by
    simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_neg]
    congr 2; ring
  rwa [he] at ht

theorem path (h : Shifts 2 5 5 3 P Q U V)
    (h₁ : Low (near 0 t b U) 2) (h₂ : Low (near 0 t b V) 5) :
    ∃ t b : K, Low (near 0 t b P) 2 ∧ Low (near 0 t b Q) 5 := by
  induction h generalizing t b with
  | refl => exact ⟨_,_,h₁,h₂⟩
  | push _ tie _ _ _ ih => exact ih (h₁.undo tie.ap) (h₂.undo tie.ap)

structure Piece (P : Plane K) (e : ℕ) (a t b : K) : Prop where
  cyclic : Cyclic P 2 (e*7)
  start : Starts (near a t b P) (e*3)
  low : Low (near a t b P) e

abbrev Triple (P Q : Plane K) (f : Polynomial K) (J : K) := Data 2 5 7 5 2 P Q f J

theorem close [CharZero K] [IsAlgClosed K] (h : Triple P Q f J) (hz : f.rootMultiplicity a = 3) :
    ∃ t b, Piece P 2 a t b ∧ Piece Q 5 a t b := by
  have hh := h.chart hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U,V,hp,_,tie⟩ := hh.forced (by decide +kernel) (a := 11) (b := 5)
    (by decide) (by decide)
  have hi : near (0:K) 0 0 = AlgHom.id K (Plane K) := by
    ext i
    fin_cases i
    all_goals simp [near]
  obtain ⟨t,b,h₁,h₂⟩ := path hp (t := 0) (b := 0)
    (by rw [hi]; exact tie.first) (by rw [hi]; exact tie.second)
  have he (F : Plane K) : near 0 t b (Residue.center a F) = near a t b F := by
    simp only [near,Residue.center,subst_subst,map_add,subst_x,subst_y,subst_C,map_zero]
    congr 2; ring
  rw [he] at h₁ h₂
  refine ⟨t,b,⟨⟨h.left,h.first⟩,?_,h₁⟩,⟨⟨h.right,h.second⟩,?_,h₂⟩⟩
  · rw [← he]; exact hh.first.shift (by simp)
  · rw [← he]; exact hh.second.shift (by simp)

end J2.OneForty
