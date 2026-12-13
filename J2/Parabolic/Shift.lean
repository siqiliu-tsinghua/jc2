module

public import J2.Poles.Forced
public import J2.Double.Even
public import J2.Primitive.Column

/-! # Retaining just the first translation in a slope-two chart -/

@[expose] public section
noncomputable section
namespace J2.Parabolic
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {a t z : K} {l e : ℕ}

def near (a t : K) := subst (x K) (y K+C a+C t*x K)

def Low (P : Plane K) (e : ℕ) := Bound (inward 2 1) P (-(8*(e:ℤ)))

theorem Low.shift (h : Low P e) (hl : 2 ≤ l) (z : K) :
    Low (subst (x K) (shiftY l z) P) e :=
  Bound.subst h (bound_x _ _) (bound_shiftY (by simp; omega) z)

theorem near_comm (a t z : K) (l : ℕ) (P : Plane K) :
    near a t (subst (x K) (shiftY l z) P) = subst (x K) (shiftY l z) (near a t P) := by
  simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
  congr 2
  ring

theorem Low.undo (h : Low (near 0 t (subst (x K) (shiftY l z) P)) e) (hl : 0 < l) :
    Low (near 0 (if l = 1 then t+z else t) P) e := by
  split
  · rename_i he
    subst l
    simpa [near,subst_subst,shiftY,add_mul,add_assoc] using h
  · rename_i hn
    have ht := h.shift (l := l) (by omega) (-z)
    rw [near_comm,subst_subst] at ht
    simpa [shiftY,add_assoc] using ht

theorem shift_path (h : Shifts 2 3 7 4 P Q U V)
    (h₁ : Low (near 0 t U) 2) (h₂ : Low (near 0 t V) 3) :
    ∃ u : K, Low (near 0 u P) 2 ∧ Low (near 0 u Q) 3 := by
  induction h generalizing t with
  | refl => exact ⟨_,h₁,h₂⟩
  | push _ tie _ _ _ ih => exact ih (h₁.undo tie.ap) (h₂.undo tie.ap)

structure Close (P : Plane K) (e : ℕ) (a t : K) : Prop where
  parity : Congruent P 2 (9*e)
  start : Starts (near a t P) (4*e)
  low : Low (near a t P) e

theorem Close.shift (h : Close P e a t) (hl : 2 ≤ l) (hz : z = 0 ∨ l ≡ 1 [MOD 2]) :
    Close (subst (x K) (shiftY l z) P) e a t := by
  refine ⟨h.parity.shift hz,?_,?_⟩
  · rw [near_comm]
    exact h.start.shift (by simp [shiftY,show l ≠ 0 by omega])
  · rw [near_comm]
    exact h.low.shift hl z

theorem close [CharZero K] [IsAlgClosed K] (hp : Congruent P 2 18) (hq : Congruent Q 2 27)
    (h : Chart (subst (x K) (y K+C a) P) (subst (x K) (y K+C a) Q) 2 3 9 7 4) :
    ∃ t : K, Close P 2 a t ∧ Close Q 3 a t := by
  obtain ⟨U,V,path,_,tie⟩ := h.forced (by decide +kernel) (a := 2) (b := 1) (by decide) (by decide)
  have hi : near (0:K) 0 = AlgHom.id K (Plane K) := by
    ext i
    fin_cases i
    all_goals simp [near]
  obtain ⟨t,h₁,h₂⟩ := shift_path path (t := 0)
    (by rw [hi]; exact tie.first) (by rw [hi]; exact tie.second)
  have he : ∀ F : Plane K, near 0 t (subst (x K) (y K+C a) F) = near a t F := by
    intro F
    simp [near,subst_subst,add_right_comm]
  rw [he] at h₁ h₂
  refine ⟨t,⟨hp,?_,h₁⟩,⟨hq,?_,h₂⟩⟩
  · rw [← he]; exact h.first.shift (by simp)
  · rw [← he]; exact h.second.shift (by simp)

end J2.Parabolic
